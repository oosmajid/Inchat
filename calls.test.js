// Run with node --test calls.test.js. Use the actual inline call code without
// starting the server, accessing room data, or requesting device permissions.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const vm = require('node:vm');
const source = require('node:fs').readFileSync(__dirname + '/s.py', 'utf8');
const calls = source.slice(source.indexOf('let iceConfig ='), source.indexOf("window.addEventListener('beforeunload', beaconHangup)"));

function load(){
    const scope = vm.createContext({console, AbortController, setTimeout, clearTimeout});
    vm.runInContext(calls, scope);
    return scope;
}

test('selected route, worst fresh loss and interval delays', ()=>{
    const {readQuality} = load();
    const old = new Map([
        ['v', {totalPacketSendDelay:1, packetsSent:100}],
        ['a', {jitterBufferDelay:1, jitterBufferEmittedCount:100}],
        ['stale', {reportsReceived:2}]
    ]);
    const stats = new Map([
        ['transport', {type:'transport', selectedCandidatePairId:'used'}],
        ['used', {type:'candidate-pair', currentRoundTripTime:.08, availableOutgoingBitrate:500000}],
        ['unused', {type:'candidate-pair', nominated:true, state:'succeeded', currentRoundTripTime:1}],
        ['v', {id:'v', type:'outbound-rtp', totalPacketSendDelay:3, packetsSent:110}],
        ['a', {id:'a', type:'inbound-rtp', jitterBufferDelay:2, jitterBufferEmittedCount:110}],
        ['loss', {type:'remote-inbound-rtp', fractionLost:.12}],
        ['stale', {id:'stale', type:'remote-inbound-rtp', reportsReceived:2, fractionLost:.8}],
        ['other', {type:'remote-inbound-rtp', fractionLost:0}]
    ]);
    const m = readQuality(stats, old);
    assert.equal(m.rtt, .08);
    assert.equal(m.bandwidth, 500000);
    assert.equal(m.loss, .12);
    assert.equal(m.queue, .2);
    assert.equal(m.incomingDelay, .1);
});

test('immediate backoff, sustained pressure and gradual recovery', ()=>{
    const {chooseVideoLevel} = load();
    const state = {level:4, strikes:0, healthy:0};
    const step = m => state.level = chooseVideoLevel(state, m);
    assert.equal(step({incomingDelay:.6}), 4);
    assert.equal(step({loss:.04}), 4);
    assert.equal(step({loss:.04}), 3);
    assert.equal(step({queue:.15}), 1);
    assert.equal(step({loss:.12}), 0);
    for(let i=0; i<5; i++) assert.equal(step({bandwidth:4000000}), 0);
    assert.equal(step({bandwidth:4000000}), 1);
    assert.equal(step({cpu:true}), 1);
    assert.equal(step({cpu:true}), 0);
    state.level = 4;
    assert.equal(step({bandwidth:350000}), 4);
    assert.equal(step({bandwidth:350000}), 0);
});

test('early ICE survives ringing and a previous hangup cannot end this call', async ()=>{
    const scope = load();
    vm.runInContext("incomingActive=true; callId='new'", scope);
    const c = {candidate:'test'};
    await scope.handleSignal('guest', {t:'cand', id:'new', c});
    await scope.handleSignal('guest', {t:'hangup', id:'old'});
    const received = [];
    const peer = {addIceCandidate: async candidate=>received.push(candidate)};
    scope.peer = peer;
    vm.runInContext('pc=peer', scope);
    await scope.flushCands(peer);
    await scope.flushCands(peer);
    assert.deepEqual(received, [c]);
});

test('late microphone permission after hangup releases device', async ()=>{
    const scope = load();
    let stopped = false;
    scope.navigator = {mediaDevices:{getUserMedia:async ()=>({
        getTracks:()=>[{stop(){stopped=true;}}]
    })}};
    assert.equal(await scope.getLocalMedia('audio', {}), false);
    assert.equal(stopped, true);
});

test('playout hints are synchronized and reset only after fresh recovery samples', ()=>{
    const scope = load();
    const audio = {jitterBufferTarget:null};
    const video = {playoutDelayHint:null};
    const unsupported = {set jitterBufferTarget(value){throw new Error('unsupported');}};
    const peer = {getReceivers:()=>[unsupported, audio, video, {}]};
    const state = {catchup:0, drained:0};
    const sample = delay=>scope.updatePlayout(peer, state, delay, 5000);
    sample(.19);
    assert.equal(audio.jitterBufferTarget, null);
    sample(.2);
    assert.equal(audio.jitterBufferTarget, 20);
    assert.equal(video.playoutDelayHint, .02);
    sample(.5);
    assert.equal(audio.jitterBufferTarget, 10);
    sample(1.1);
    assert.equal(audio.jitterBufferTarget, 0);
    sample(2.2);
    assert.equal(state.catchup, 4);
    sample(null);
    sample(.18);
    sample(.09);
    assert.equal(state.catchup, 4);
    sample(.05);
    assert.equal(state.catchup, 0);
    assert.equal(audio.jitterBufferTarget, null);
    assert.equal(video.playoutDelayHint, null);
});

test('recent displayed frames trigger bounded feedback even without buffer stats', ()=>{
    const scope = load();
    vm.runInContext("callKind='video'", scope);
    const sent = [];
    scope.signalSend = msg=>sent.push(msg.tier);
    const peer = {getReceivers:()=>[]};
    const state = {catchup:0, drained:0, reportedTier:0, nextReport:0, frameDelay:1.2, frameAt:500};
    scope.updatePlayout(peer, state, null, 600);
    scope.updatePlayout(peer, state, .1, 900);
    scope.updatePlayout(peer, state, 2.4, 1700);
    scope.updatePlayout(peer, state, 2.4, 4700);
    assert.deepEqual(sent, [3,4,4]);
    scope.updatePlayout(peer, state, .05, 5700);
    scope.updatePlayout(peer, state, .05, 6700);
    assert.equal(state.catchup, 0);
});

test('peer pressure expires even if the feedback channel goes away', async ()=>{
    const scope = load();
    scope.performance = {now:()=>100};
    const state = scope.state = {level:4, strikes:0, healthy:5};
    vm.runInContext("callKind='video'; callActive=true; callId='live'; qualityState=state", scope);
    await scope.handleSignal('guest', {t:'playout', tier:9, id:'live'});
    assert.equal(state.peerLimit, undefined);
    await scope.handleSignal('guest', {t:'playout', tier:3, id:'live'});
    state.level = scope.chooseVideoLevel(state, {}, 200);
    assert.equal(state.level, 1);
    for(let i=1;i<=5;i++) assert.equal(scope.chooseVideoLevel(state, {}, 200+i*1000), 1);
    for(let i=1;i<=6;i++) state.level = scope.chooseVideoLevel(state, {}, 6000+i*1000);
    assert.equal(state.level, 2);
});
