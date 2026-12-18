import {
  AcesToneMapping,
  addTask,
  addToScene,
  computeProceduralSkySunColor,
  createBloomPostProcessTask,
  createCylinder,
  createDirectionalLight,
  createDisc,
  createEngine,
  createFreeCamera,
  createHemisphericLight,
  createMeshFromData,
  createPbrMaterial,
  createPcfDirectionalShadowGenerator,
  createPolyhedron,
  createRenderTarget,
  createRenderTask,
  createSceneContext,
  createShaderMaterial,
  createSphere,
  createSphereData,
  createStandardMaterial,
  createTorus,
  createTransformNode,
  enableSkeletonShadows,
  loadProceduralSkyEnvironment,
  markMaterialUboDirty,
  onBeforeRender,
  registerSceneWithShadowSupport,
  setFog,
  setLightDiffuseColor,
  setLightIntensity,
  setMeshVisible,
  setPbrClearCoat,
  setPbrEmissive,
  setPbrSheen,
  setShaderUniform,
  setShaderVector3,
  setShadowTaskCasterMeshes,
  setThinInstanceColors,
  setThinInstances,
  startEngine,
  updateMeshColors,
  updateMeshNormals,
  updateMeshPositions,
  updateProceduralSkyEnvironment,
} from '@babylonjs/lite';
import { createUnicorn } from './unicorn.js';
import { createUnicornModel } from './unicornModel.js';

// ---------- constantes ----------
const WORLD_RADIUS = 85;
const GRAVITY = 25;
const JUMP_SPEED = 10;      // altura máxima do pulo ≈ 2 m
const FLY_TIME = 3;         // segundos de voo com a energia cheia
const FLY_LIFT = 6;         // velocidade de subida segurando Espaço
const FLY_CEILING = 22;     // altura máxima acima do chão
const ENERGY_RECHARGE = 1.5; // energia recuperada por segundo no chão
const SWIM_SLOWDOWN = 0.45; // na água anda a 45% da velocidade
const SWIM_DEPTH = 1.0;     // quanto o corpo afunda: a água fica na altura da barriga
const SWIM_JUMP = 8;        // pulo mais fraco saindo da água
const WALK_SPEED = 5;   // casado com a passada do modelo (ver unicornModel.js)
const RUN_SPEED = 7.5;
const PLAYER_RADIUS = 0.6;
const COLLECT_RADIUS = 1.8;

// capacidade fixa das instâncias: o mapa muda, mas as malhas são as mesmas
const MAX_PASTELS = 16;
const MAX_PILLARS = 10;
const MAX_TREES = 150;
const FLOWER_COUNT = 700;
const MAX_SPARKS = 600;

const FLAVORS = [
  'de carne', 'de queijo', 'de frango com catupiry', 'de pizza', 'de palmito',
  'de camarão', 'de calabresa', 'de carne seca', 'de milho', 'de bauru',
  'de brócolis', 'de banana com canela', 'de chocolate', 'de doce de leite', 'de romeu e julieta',
];

const TAU = Math.PI * 2;

// ---------- utilidades de matemática e cor ----------
const clamp = (v, min, max) => Math.min(Math.max(v, min), max);
const lerp = (a, b, t) => a + (b - a) * t;
const smoothstep = (x, min, max) => {
  const t = clamp((x - min) / (max - min), 0, 1);
  return t * t * (3 - 2 * t);
};
const hex = (h) => {
  const n = parseInt(h.slice(1), 16);
  return [(n >> 16) / 255, ((n >> 8) & 255) / 255, (n & 255) / 255];
};
const mix = (a, b, t, out = [0, 0, 0]) => {
  for (let i = 0; i < 3; i++) out[i] = lerp(a[i], b[i], t);
  return out;
};
const toLinear = (c) => c.map((v) => (v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4));
// ACES (aproximação de Narkowicz) e sua inversa, para a neblina sair da cor do céu
const aces = (x) => (x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14);
const unAces = (y) => {
  let lo = 0, hi = 16;
  for (let i = 0; i < 30; i++) { const m = (lo + hi) / 2; if (aces(m) < y) lo = m; else hi = m; }
  return (lo + hi) / 2;
};
const hsl = (h, s, l) => {
  const k = (n) => (n + h * 12) % 12;
  const a = s * Math.min(l, 1 - l);
  const f = (n) => l - a * Math.max(-1, Math.min(k(n) - 3, 9 - k(n), 1));
  return [f(0), f(8), f(4)];
};

// matriz coluna-maior: escala, giro em Y e posição
function writeMatrix(out, i, x, y, z, sx = 1, sy = sx, sz = sx, ry = 0) {
  const c = Math.cos(ry), s = Math.sin(ry), o = i * 16;
  out[o] = c * sx; out[o + 1] = 0; out[o + 2] = -s * sx; out[o + 3] = 0;
  out[o + 4] = 0; out[o + 5] = sy; out[o + 6] = 0; out[o + 7] = 0;
  out[o + 8] = s * sz; out[o + 9] = 0; out[o + 10] = c * sz; out[o + 11] = 0;
  out[o + 12] = x; out[o + 13] = y; out[o + 14] = z; out[o + 15] = 1;
}
// instância "estacionada": escala zero, não aparece
const parkMatrix = (out, i) => writeMatrix(out, i, 0, 0, 0, 0);

// gerador pseudoaleatório com semente: cada partida sorteia uma semente nova
function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const randomSeed = () => Math.floor(Math.random() * 2 ** 32);
let rand = mulberry32(randomSeed());

// formato do relevo, sorteado junto com o mapa
const relief = { a: 1.2, b: 0.6, fx: 0.05, fz: 0.06, px: 0, pz: 0, hills: [], lake: null };

function terrainHeight(x, z) {
  let h = relief.a * Math.sin(x * relief.fx + relief.px) * Math.cos(z * relief.fz + relief.pz)
    + relief.b * Math.sin(x * 0.13 + relief.pz) * Math.sin(z * 0.11 + relief.px);
  for (const hill of relief.hills) h += hill.h * Math.exp(-((x - hill.x) ** 2 + (z - hill.z) ** 2) / hill.s);
  const lake = relief.lake;
  if (lake) {
    // bacia: afunda o terreno até 2,5 m abaixo da água, suavizando até a margem
    const d = Math.hypot(x - lake.x, z - lake.z);
    if (d < lake.r + 6) h += (lake.level - 2.5 - h) * (1 - smoothstep(d, lake.r - 3, lake.r + 6));
  }
  const r = Math.hypot(x, z);
  if (r > 80) h += Math.min((r - 80) ** 2 * 0.05, 12); // morros na borda
  return h;
}

// altura da água num ponto (-Infinity fora do lago)
function waterLevelAt(x, z) {
  const lake = relief.lake;
  return lake && Math.hypot(x - lake.x, z - lake.z) < lake.r + 6 ? lake.level : -Infinity;
}

// ---------- interface ----------
const $ = (id) => document.getElementById(id);

let toastTimer;
function showToast(text) {
  const el = $('toast');
  el.textContent = text;
  el.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => el.classList.remove('show'), 1800);
}

const formatTime = (s) => `${String(Math.floor(s / 60)).padStart(2, '0')}:${String(Math.floor(s % 60)).padStart(2, '0')}`;

// ---------- som ----------
// Tudo passa por um volume geral: dá para silenciar (M) e o áudio é suspenso
// quando a aba some ou a página fecha, para nenhum som ficar tocando sozinho.
let audioCtx;
let master;
let muted = localStorage.getItem('unimu-muted') === '1';

function ensureAudio() {
  if (audioCtx) return audioCtx;
  audioCtx = new AudioContext();
  master = audioCtx.createGain();
  master.gain.value = muted ? 0 : 1;
  master.connect(audioCtx.destination);
  return audioCtx;
}

function setMuted(on) {
  muted = on;
  localStorage.setItem('unimu-muted', on ? '1' : '0');
  if (master) master.gain.setTargetAtTime(on ? 0 : 1, audioCtx.currentTime, 0.05);
  $('mute').textContent = on ? '🔇' : '🔊';
}

// o áudio só toca com a aba visível e o jogo rodando
function syncAudio() {
  if (!audioCtx || audioCtx.state === 'closed') return;
  if (document.hidden || state === 'paused') audioCtx.suspend();
  else audioCtx.resume();
}

// fechar ou sair da página encerra o áudio de vez (o laço da chuva não fica tocando)
addEventListener('pagehide', () => {
  audioCtx?.close();
  audioCtx = null;
  rainGain = null;
});

function tone(freq, dur, { type = 'sine', vol = 0.15, slideTo, delay = 0 } = {}) {
  if (!audioCtx) return;
  const t0 = audioCtx.currentTime + delay;
  const osc = audioCtx.createOscillator();
  const gain = audioCtx.createGain();
  osc.type = type;
  osc.frequency.setValueAtTime(freq, t0);
  if (slideTo) osc.frequency.exponentialRampToValueAtTime(slideTo, t0 + dur);
  gain.gain.setValueAtTime(vol, t0);
  gain.gain.exponentialRampToValueAtTime(0.001, t0 + dur);
  osc.connect(gain).connect(master);
  osc.start(t0);
  osc.stop(t0 + dur);
}

// Ruído com algumas variações por duração: cada som sorteia uma, para respingos e trovões
// não saírem idênticos. "brown" é o ruído grave (integra o branco), bom para trovão.
const noiseCache = new Map();
function noiseBuffer(seconds, color = 'white') {
  const key = `${seconds}-${color}`;
  if (!noiseCache.has(key)) {
    const variants = [];
    for (let v = 0; v < 4; v++) {
      const buf = audioCtx.createBuffer(1, Math.floor(audioCtx.sampleRate * seconds), audioCtx.sampleRate);
      const data = buf.getChannelData(0);
      let last = 0;
      for (let i = 0; i < data.length; i++) {
        const white = Math.random() * 2 - 1;
        if (color === 'brown') { last = (last + 0.02 * white) / 1.02; data[i] = last * 3.5; } else data[i] = white;
      }
      variants.push(buf);
    }
    noiseCache.set(key, variants);
  }
  const variants = noiseCache.get(key);
  return variants[Math.floor(Math.random() * variants.length)];
}

const vary = (v, amount) => v * (1 + (Math.random() * 2 - 1) * amount);

function noiseBurst(seconds, filterType, freq, vol, attack, release, { delay = 0, color = 'white', q = 1 } = {}) {
  if (!audioCtx) return;
  const t0 = audioCtx.currentTime + delay;
  const src = audioCtx.createBufferSource();
  src.buffer = noiseBuffer(seconds, color);
  src.playbackRate.value = vary(1, 0.12);
  const filter = audioCtx.createBiquadFilter();
  filter.type = filterType;
  filter.frequency.value = vary(freq, 0.2);
  filter.Q.value = q;
  const gain = audioCtx.createGain();
  gain.gain.setValueAtTime(0.001, t0);
  gain.gain.exponentialRampToValueAtTime(vol, t0 + attack);
  gain.gain.exponentialRampToValueAtTime(0.001, t0 + release);
  src.connect(filter).connect(gain).connect(master);
  src.start(t0);
  src.stop(t0 + seconds);
}

const sfx = {
  jump: () => tone(vary(280, 0.06), 0.18, { type: 'triangle', vol: 0.1, slideTo: vary(620, 0.06) }),
  // bater de asas: um "fuuf" de ar, cada um um pouco diferente (antes era um bipe repetido)
  flap: () => noiseBurst(0.2, 'bandpass', 420, vary(0.07, 0.3), 0.03, 0.18, { q: 0.8 }),
  collect: () => {
    const up = vary(1, 0.04);
    [660, 880, 1320].forEach((f, i) => tone(f * up, 0.18, { delay: i * 0.07, vol: 0.12 }));
  },
  splash: (vol) => {
    noiseBurst(0.5, 'bandpass', 900, vol, 0.01, 0.45);
    noiseBurst(0.35, 'lowpass', 300, vol * 0.6, 0.01, 0.3, { color: 'brown' }); // o "tchibum" grave
  },
  // o som do trovão chega depois do clarão; ronco grave com um estalo no começo
  thunder: () => {
    const delay = 0.3 + Math.random() * 0.8;
    noiseBurst(3.5, 'lowpass', 140, 0.7, 0.15, vary(3.2, 0.15), { delay, color: 'brown' });
    noiseBurst(0.6, 'lowpass', 900, 0.25, 0.02, 0.5, { delay });
  },
  win: () => [523, 659, 784, 1047, 784, 1047].forEach((f, i) => tone(f, 0.25, { type: 'triangle', delay: i * 0.12 })),
};

// Som de chuva: duas camadas de ruído com loops de tamanhos diferentes (o padrão não se repete
// de forma perceptível) e um volume que ondula devagar, como rajadas.
let rainGain;
function ensureRainSound() {
  if (rainGain || !audioCtx) return;
  rainGain = audioCtx.createGain();
  rainGain.gain.value = 0;
  rainGain.connect(master);
  for (const [seconds, type, freq, q, vol] of [[5.3, 'bandpass', 1300, 0.5, 1], [7.1, 'highpass', 4200, 0.7, 0.35]]) {
    const src = audioCtx.createBufferSource();
    src.buffer = noiseBuffer(seconds);
    src.loop = true;
    const filter = audioCtx.createBiquadFilter();
    filter.type = type;
    filter.frequency.value = freq;
    filter.Q.value = q;
    const layer = audioCtx.createGain();
    layer.gain.value = vol;
    // rajadas: um oscilador lento mexe no volume de cada camada
    const lfo = audioCtx.createOscillator();
    lfo.frequency.value = 0.07 + Math.random() * 0.08;
    const depth = audioCtx.createGain();
    depth.gain.value = vol * 0.3;
    lfo.connect(depth).connect(layer.gain);
    lfo.start();
    src.connect(filter).connect(layer).connect(rainGain);
    src.start(0, Math.random() * seconds);
  }
}

// ---------- shaders ----------
// céu em degradê, sem neblina, sempre em volta da câmera
const SKY_WGSL = `
struct VertexOutput {
  @builtin(position) position: vec4<f32>,
  @location(0) dir: vec3<f32>,
};
@vertex
fn mainVertex(input: VertexInput) -> VertexOutput {
  var out: VertexOutput;
  out.position = shaderSystem.viewProjection * shaderSystem.world * vec4<f32>(input.position, 1.0);
  out.dir = normalize(input.position);
  return out;
}
@fragment
fn mainFragment(input: VertexOutput) -> @location(0) vec4<f32> {
  let d = normalize(input.dir);
  var c = mix(shaderUniforms.bottom, shaderUniforms.top, pow(smoothstep(-0.05, 0.7, d.y), 0.8));
  // faixa clarinha no horizonte
  c = mix(c, shaderUniforms.bottom * 1.06, exp(-abs(d.y) * 14.0) * 0.5);
  // disco do sol com halo (o bloom faz o resto)
  let s = max(dot(d, normalize(shaderUniforms.sunDir)), 0.0);
  c = c + shaderUniforms.sunColor * (smoothstep(0.9993, 0.9997, s) * 0.9 + pow(s, 48.0) * 0.22 + pow(s, 5.0) * 0.08);
  return vec4<f32>(c, 1.0);
}`;

// relevo do mapa, igual ao terrainHeight() do JavaScript, para a grama e a água no shader
const TERRAIN_WGSL = `
fn hill(x: f32, z: f32, hl: vec4<f32>) -> f32 {
  return hl.z * exp(-((x - hl.x) * (x - hl.x) + (z - hl.y) * (z - hl.y)) / hl.w);
}
fn terrainHeight(x: f32, z: f32) -> f32 {
  let r = shaderUniforms.relief;
  let ph = shaderUniforms.phase;
  var h = r.x * sin(x * r.z + ph.x) * cos(z * r.w + ph.y) + r.y * sin(x * 0.13 + ph.y) * sin(z * 0.11 + ph.x);
  h += hill(x, z, shaderUniforms.hill0) + hill(x, z, shaderUniforms.hill1) + hill(x, z, shaderUniforms.hill2);
  let lk = shaderUniforms.lake;
  if (ph.z > 0.5) {
    let d = distance(vec2<f32>(x, z), lk.xy);
    if (d < lk.z + 6.0) { h += (lk.w - 2.5 - h) * (1.0 - smoothstep(lk.z - 3.0, lk.z + 6.0, d)); }
  }
  let rr = length(vec2<f32>(x, z));
  if (rr > 80.0) { h += min((rr - 80.0) * (rr - 80.0) * 0.05, 12.0); }
  return h;
}`;
const TERRAIN_UNIFORMS = ['relief', 'phase', 'lake', 'hill0', 'hill1', 'hill2'].map((name) => ({ name, type: 'vec4<f32>' }));

// Grama: folhas fixas espalhadas pelo campo inteiro (a matriz da instância guarda o lugar,
// o giro e a altura de cada uma); a altura do chão vem do relevo calculado no próprio shader.
const GRASS_WGSL = `
struct VertexOutput {
  @builtin(position) position: vec4<f32>,
  @location(0) h: f32,
  @location(1) tint: vec3<f32>,
  @location(2) worldPos: vec3<f32>,
};
${TERRAIN_WGSL}
@vertex
fn mainVertex(input: VertexInput) -> VertexOutput {
  var out: VertexOutput;
  let t = shaderUniforms.center.w;
  let xz = input.world3.xz;
  let ground = terrainHeight(xz.x, xz.y);

  // bem longe, já dentro da neblina, a folha encolhe até sumir; debaixo d'água não nasce
  let far = distance(xz, shaderSystem.cameraPosition.xz);
  var grow = 1.0 - smoothstep(shaderUniforms.grassArea.x, shaderUniforms.grassArea.z, far);
  if (shaderUniforms.phase.z > 0.5 && ground < shaderUniforms.lake.w + 0.1) { grow = 0.0; }

  let shape = mat3x3<f32>(input.world0.xyz, input.world1.xyz, input.world2.xyz);
  var local = shape * (input.position * vec3<f32>(1.0, grow, 1.0));
  let k = input.position.y * input.position.y;
  // vento: ondas largas passando pelo campo + tremidinha
  let wave = sin(t * 1.6 + xz.x * 0.18 + xz.y * 0.11) * 0.5 + 0.5;
  let sway = (wave * 0.35 + sin(t * 4.3 + xz.x * 1.7 + xz.y * 1.3) * 0.06) * shaderUniforms.grassArea.y;
  local += vec3<f32>(0.8, 0.0, 0.45) * sway * k;
  // o unicórnio amassa a grama em volta das patas
  let away = xz - shaderUniforms.player.xz;
  let near = length(away);
  if (near < 1.3 && abs(shaderUniforms.player.y - ground) < 1.0) {
    local += vec3<f32>(away.x, -0.6 * near, away.y) / max(near, 0.001) * (1.3 - near) * k * 0.9;
  }
  let world = vec3<f32>(xz.x, ground, xz.y) + local;
  out.position = shaderSystem.viewProjection * vec4<f32>(world, 1.0);
  out.h = input.position.y;
  out.tint = input.instanceColor.rgb;
  out.worldPos = world;
  return out;
}
@fragment
fn mainFragment(input: VertexOutput) -> @location(0) vec4<f32> {
  let base = mix(shaderUniforms.low, shaderUniforms.tip, input.h) * input.tint;
  var c = base * (shaderUniforms.light.y + shaderUniforms.light.x * (0.35 + 0.65 * input.h));
  let d = distance(shaderSystem.cameraPosition.xyz, input.worldPos);
  c = mix(c, shaderUniforms.fogColor, clamp((d - shaderUniforms.fog.x) / (shaderUniforms.fog.y - shaderUniforms.fog.x), 0.0, 1.0));
  return vec4<f32>(c, 1.0);
}`;

// Borboletas: as asas batem no shader (cada uma no seu ritmo, guardado no alfa da cor);
// uv.x vai de 0 na raiz a 1 na borda da asa (-1 no corpo), para pintar borda e pintinhas
const BUTTERFLY_WGSL = `
struct VertexOutput {
  @builtin(position) position: vec4<f32>,
  @location(0) uv: vec2<f32>,
  @location(1) color: vec3<f32>,
  @location(2) worldPos: vec3<f32>,
};
@vertex
fn mainVertex(input: VertexInput) -> VertexOutput {
  var out: VertexOutput;
  let t = shaderUniforms.time.x;
  let phase = input.instanceColor.a * 6.2832;
  // batida rápida com uma pausa planando de vez em quando
  let glide = smoothstep(0.6, 0.95, sin(t * 0.7 + phase * 3.0));
  let flap = mix(sin(t * 15.0 + phase) * 0.95 + 0.25, 0.35, glide);
  var p = input.position;
  let span = abs(p.x);
  if (span > 0.0) {
    p = vec3<f32>(sign(p.x) * span * cos(flap), p.y + span * sin(flap), p.z);
  }
  let inst = mat4x4<f32>(input.world0, input.world1, input.world2, input.world3);
  let wp = inst * vec4<f32>(p, 1.0);
  out.position = shaderSystem.viewProjection * wp;
  out.uv = input.uv;
  out.color = input.instanceColor.rgb;
  out.worldPos = wp.xyz;
  return out;
}
@fragment
fn mainFragment(input: VertexOutput) -> @location(0) vec4<f32> {
  var c: vec3<f32>;
  if (input.uv.x < 0.0) {
    c = vec3<f32>(0.16, 0.12, 0.2);
  } else {
    // miolo mais claro, cor no meio, borda escura com pintinhas brancas
    c = mix(mix(vec3<f32>(1.0, 0.97, 0.9), input.color, smoothstep(0.05, 0.45, input.uv.x)), input.color * 0.35, smoothstep(0.8, 0.88, input.uv.x));
    let spot = step(0.86, input.uv.x) * step(input.uv.x, 0.95) * step(0.6, fract(input.uv.y * 9.0));
    c = mix(c, vec3<f32>(1.0), spot * 0.85);
  }
  c = c * shaderUniforms.light.x;
  let d = distance(shaderSystem.cameraPosition.xyz, input.worldPos);
  c = mix(c, shaderUniforms.fogColor, clamp((d - shaderUniforms.fog.x) / (shaderUniforms.fog.y - shaderUniforms.fog.x), 0.0, 1.0));
  return vec4<f32>(c, 1.0);
}`;

// Água: ondinhas por soma de senos, reflexo do céu (Fresnel) e o brilho do sol
const WATER_WGSL = `
struct VertexOutput {
  @builtin(position) position: vec4<f32>,
  @location(0) worldPos: vec3<f32>,
};
@vertex
fn mainVertex(input: VertexInput) -> VertexOutput {
  var out: VertexOutput;
  let wp = shaderSystem.world * vec4<f32>(input.position, 1.0);
  out.position = shaderSystem.viewProjection * wp;
  out.worldPos = wp.xyz;
  return out;
}
@fragment
fn mainFragment(input: VertexOutput) -> @location(0) vec4<f32> {
  let p = input.worldPos.xz;
  let t = shaderUniforms.params.x;
  var g = vec2<f32>(0.0);
  g += vec2<f32>(0.9, 0.0) * cos(p.x * 0.9 + t * 1.3) * 0.07;
  g += vec2<f32>(0.0, 0.7) * cos(p.y * 0.7 - t * 1.1) * 0.07;
  g += vec2<f32>(1.0, 1.0) * cos((p.x + p.y) * 1.7 + t * 2.1) * 0.035;
  g += vec2<f32>(2.9, -1.3) * cos(p.x * 2.9 - p.y * 1.3 + t * 3.1) * 0.012;
  g += vec2<f32>(-1.9, 3.3) * cos(-p.x * 1.9 + p.y * 3.3 + t * 2.7) * 0.01;
  let n = normalize(vec3<f32>(-g.x, 1.0, -g.y));
  let v = normalize(shaderSystem.cameraPosition.xyz - input.worldPos);
  let fres = 0.04 + 0.96 * pow(1.0 - max(dot(n, v), 0.0), 5.0);
  let r = reflect(-v, n);
  let sky = mix(shaderUniforms.skyBottom, shaderUniforms.skyTop, smoothstep(-0.05, 0.6, r.y));
  // mais clarinho perto da margem
  let shore = smoothstep(shaderUniforms.params.y - 7.0, shaderUniforms.params.y, distance(p, shaderUniforms.params.zw));
  var c = mix(shaderUniforms.deep, shaderUniforms.shallow, shore * 0.7);
  c = mix(c, sky, clamp(fres * 0.9, 0.0, 1.0));
  let s = max(dot(r, normalize(shaderUniforms.sunDir)), 0.0);
  c += shaderUniforms.sunColor * (pow(s, 280.0) * 1.4 + pow(s, 40.0) * 0.08);
  let d = distance(shaderSystem.cameraPosition.xyz, input.worldPos);
  c = mix(c, shaderUniforms.fogColor, clamp((d - shaderUniforms.fog.x) / (shaderUniforms.fog.y - shaderUniforms.fog.x), 0.0, 1.0));
  return vec4<f32>(c, mix(0.78, 0.97, fres));
}`;

// brilho aditivo: mais forte onde a superfície encara a câmera; com "fade", some para cima (feixe de luz)
const GLOW_WGSL = `
struct VertexOutput {
  @builtin(position) position: vec4<f32>,
  @location(0) normal: vec3<f32>,
  @location(1) worldPos: vec3<f32>,
  @location(2) localY: f32,
};
@vertex
fn mainVertex(input: VertexInput) -> VertexOutput {
  var out: VertexOutput;
  let wp = shaderSystem.world * vec4<f32>(input.position, 1.0);
  out.position = shaderSystem.viewProjection * wp;
  out.worldPos = wp.xyz;
  out.normal = (shaderSystem.world * vec4<f32>(input.normal, 0.0)).xyz;
  out.localY = input.position.y;
  return out;
}
@fragment
fn mainFragment(input: VertexOutput) -> @location(0) vec4<f32> {
  let v = normalize(shaderSystem.cameraPosition.xyz - input.worldPos);
  let facing = abs(dot(normalize(input.normal), v));
  var a = pow(facing, shaderUniforms.power) * shaderUniforms.strength;
  if (shaderUniforms.fade > 0.0) {
    a = a * clamp(0.5 - input.localY / shaderUniforms.fade, 0.0, 1.0);
  }
  return vec4<f32>(shaderUniforms.color * a, a);
}`;

function glowMaterial(color, strength, power, fade = 0) {
  return createShaderMaterial({
    vertexSource: GLOW_WGSL,
    fragmentSource: GLOW_WGSL,
    attributes: ['position', 'normal'],
    uniforms: [
      'world', 'viewProjection', 'cameraPosition',
      { name: 'color', type: 'vec3<f32>', defaultValue: color },
      { name: 'strength', type: 'f32', defaultValue: strength },
      { name: 'power', type: 'f32', defaultValue: power },
      { name: 'fade', type: 'f32', defaultValue: fade },
    ],
    needAlphaBlending: true,
    blendMode: 'additive',
    depthWrite: false,
    backFaceCulling: false,
  });
}

// ---------- geometria ----------
// junta várias peças (posições, normais, índices) numa malha só
function mergeParts(parts) {
  let vCount = 0, iCount = 0;
  for (const p of parts) { vCount += p.positions.length / 3; iCount += p.indices.length; }
  const positions = new Float32Array(vCount * 3);
  const normals = new Float32Array(vCount * 3);
  const indices = new Uint32Array(iCount);
  let vo = 0, io = 0;
  for (const p of parts) {
    const n = p.positions.length / 3;
    for (let i = 0; i < n; i++) {
      positions[(vo + i) * 3] = p.positions[i * 3] + (p.x ?? 0);
      positions[(vo + i) * 3 + 1] = p.positions[i * 3 + 1] + (p.y ?? 0);
      positions[(vo + i) * 3 + 2] = p.positions[i * 3 + 2] + (p.z ?? 0);
    }
    normals.set(p.normals, vo * 3);
    for (let i = 0; i < p.indices.length; i++) indices[io + i] = p.indices[i] + vo;
    vo += n;
    io += p.indices.length;
  }
  return { positions, normals, indices };
}

// pastel: meia-lua em pé (borda reta embaixo, curva em cima) com a beirada "beliscada"
function pastelGeometry() {
  const R = 0.6, T = 0.13, SEG = 28;
  const pos = [], nor = [], idx = [];
  const v = (x, y, z, nx, ny, nz) => { pos.push(x, y, z); nor.push(nx, ny, nz); return pos.length / 3 - 1; };
  // as duas faces
  for (const side of [1, -1]) {
    const c = v(side * T, 0, 0, side, 0, 0);
    const first = pos.length / 3;
    for (let i = 0; i <= SEG; i++) {
      const a = (i / SEG) * Math.PI;
      v(side * T, Math.sin(a) * R, Math.cos(a) * R, side, 0, 0);
    }
    for (let i = 0; i < SEG; i++) idx.push(c, first + i, first + i + 1);
  }
  // a curva
  const ring = pos.length / 3;
  for (let i = 0; i <= SEG; i++) {
    const a = (i / SEG) * Math.PI;
    const ny = Math.sin(a), nz = Math.cos(a);
    v(T, ny * R, nz * R, 0, ny, nz);
    v(-T, ny * R, nz * R, 0, ny, nz);
  }
  for (let i = 0; i < SEG; i++) {
    const a = ring + i * 2;
    idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2);
  }
  // a base reta
  const b = pos.length / 3;
  v(T, 0, R, 0, -1, 0); v(-T, 0, R, 0, -1, 0); v(T, 0, -R, 0, -1, 0); v(-T, 0, -R, 0, -1, 0);
  idx.push(b, b + 1, b + 2, b + 1, b + 3, b + 2);

  const parts = [{ positions: new Float32Array(pos), normals: new Float32Array(nor), indices: new Uint32Array(idx) }];
  const crimp = createSphereData({ segments: 6, diameter: 0.18 });
  for (let i = 0; i <= 12; i++) {
    const a = (i / 12) * Math.PI;
    parts.push({ ...crimp, y: Math.sin(a) * 0.62, z: Math.cos(a) * 0.62 });
  }
  const merged = mergeParts(parts);
  // centraliza a altura como no modelo original
  for (let i = 1; i < merged.positions.length; i += 3) merged.positions[i] -= 0.3;
  return merged;
}

// ---------- jogo ----------
async function main() {
  const canvas = $('game');
  if (!navigator.gpu) throw new Error('webgpu');
  const engine = await createEngine(canvas);
  // sem o render padrão: a cena vai para uma textura com MSAA e passa pelo bloom antes da tela
  const scene = createSceneContext(engine, { defaultRenderTask: false });
  Object.assign(scene.imageProcessing, { toneMappingEnabled: true, toneMapping: AcesToneMapping, exposure: 1.0, contrast: 1.0 });

  // efeitos simples (chuva, faíscas, ondinha) usam o material Standard
  const mat = (color, extra = {}) => Object.assign(createStandardMaterial(), {
    diffuseColor: hex(color), specularColor: [0.08, 0.08, 0.08], specularPower: 16,
  }, extra);
  // o resto é PBR, iluminado pelo céu procedural (cores em espaço linear)
  const pbr = (color, { rough = 0.8, metal = 0, emissive, alpha, doubleSided = false, env = 1 } = {}) => {
    const m = createPbrMaterial({
      baseColorFactor: [...toLinear(hex(color)), 1], roughnessFactor: rough, metallicFactor: metal,
      doubleSided, environmentIntensity: env,
    });
    if (alpha !== undefined) Object.assign(m, { alpha, alphaBlend: true });
    if (emissive) setPbrEmissive(m, emissive);
    return m;
  };
  const linear = (h) => toLinear(hex(h));
  const shadowCasters = [];
  const addMesh = (mesh, { cast = true, receive = true } = {}) => {
    mesh.receiveShadows = receive;
    if (cast) shadowCasters.push(mesh);
    addToScene(scene, mesh);
    return mesh;
  };

  // ---------- luzes, neblina, céu ----------
  // luz fraquinha de preenchimento; serve também para o clarão do trovão
  const hemi = createHemisphericLight([0, 1, 0], 0.15);
  hemi.groundColor = hex('#86c96f');
  addToScene(scene, hemi);
  const SUN_DIR = [-0.45, -0.75, -0.3];
  const sunLen = Math.hypot(...SUN_DIR);
  const TO_SUN = SUN_DIR.map((v) => -v / sunLen);
  const SKY_CLEAR = { sunDirection: TO_SUN, luminance: 1, turbidity: 2.5, rayleigh: 1.2, mieCoefficient: 0.005, mieDirectionalG: 0.8 };
  const SKY_STORM = { ...SKY_CLEAR, luminance: 0.45, turbidity: 12, rayleigh: 0.5 };
  const sun = createDirectionalLight(SUN_DIR, 2.2);
  sun.diffuse = computeProceduralSkySunColor(SKY_CLEAR);
  sun.shadowGenerator = createPcfDirectionalShadowGenerator(engine, sun, { mapSize: 4096, darkness: 0.25, bias: 0.0005, normalBias: 0.02 });
  addToScene(scene, sun);
  enableSkeletonShadows(sun.shadowGenerator); // a sombra acompanha o esqueleto animado
  const skyEnv = await loadProceduralSkyEnvironment(scene, SKY_CLEAR);

  // a neblina do PBR é somada antes do tone mapping: desfaz a curva para ela chegar na tela com a cor do céu
  const fogForPbr = (c) => toLinear(c).map((v) => (unAces(Math.min(v, 0.98)) / scene.imageProcessing.exposure) ** (1 / 2.2));
  setFog(scene, { mode: 3, start: 70, end: 190, density: 0, color: fogForPbr(hex('#e9ddfb')) });

  const skyMat = createShaderMaterial({
    vertexSource: SKY_WGSL,
    fragmentSource: SKY_WGSL,
    attributes: ['position'],
    uniforms: [
      'world', 'viewProjection',
      { name: 'top', type: 'vec3<f32>', defaultValue: hex('#7ec8ff') },
      { name: 'bottom', type: 'vec3<f32>', defaultValue: hex('#f3e6ff') },
      { name: 'sunDir', type: 'vec3<f32>', defaultValue: SUN_DIR.map((v) => -v) },
      { name: 'sunColor', type: 'vec3<f32>', defaultValue: hex('#fff1c9') },
    ],
    depthWrite: false,
    backFaceCulling: false,
  });
  const sky = createSphere(engine, { segments: 24, diameter: 800 });
  sky.material = skyMat;
  sky.renderOrder = -1000;
  sky.pickable = false;
  addMesh(sky, { cast: false, receive: false });

  const camera = createFreeCamera({ x: 0, y: 5, z: 10 }, { x: 0, y: 0, z: 0 });
  camera.fov = (60 * Math.PI) / 180;
  camera.nearPlane = 0.1;
  camera.farPlane = 600;
  addToScene(scene, camera);

  // ---------- terreno e água ----------
  const GRID = 200, SIZE = 300;
  const terrainVerts = (GRID + 1) ** 2;
  const terrainPos = new Float32Array(terrainVerts * 3);
  const terrainNor = new Float32Array(terrainVerts * 3);
  const terrainCol = new Float32Array(terrainVerts * 4);
  const terrainIdx = new Uint32Array(GRID * GRID * 6);
  for (let r = 0, k = 0; r < GRID; r++) {
    for (let c = 0; c < GRID; c++) {
      const a = r * (GRID + 1) + c, b = a + GRID + 1;
      terrainIdx.set([a, b, a + 1, a + 1, b, b + 1], k);
      k += 6;
    }
  }
  const terrainMat = pbr('#ffffff', { rough: 0.95, doubleSided: true, env: 0.9 });
  let terrain = null;

  // névoa, cores do céu e do sol que os shaders próprios (água e grama) também usam
  const fogUniforms = [
    { name: 'fogColor', type: 'vec3<f32>', defaultValue: hex('#f3e6ff') },
    { name: 'fog', type: 'vec4<f32>', defaultValue: [70, 190, 0, 0] },
  ];
  const waterMat = createShaderMaterial({
    vertexSource: WATER_WGSL,
    fragmentSource: WATER_WGSL,
    attributes: ['position'],
    uniforms: [
      'world', 'viewProjection', 'cameraPosition', ...fogUniforms,
      { name: 'params', type: 'vec4<f32>', defaultValue: [0, 16, 0, 0] }, // tempo, raio, centro x/z
      { name: 'skyTop', type: 'vec3<f32>', defaultValue: hex('#7ec8ff') },
      { name: 'skyBottom', type: 'vec3<f32>', defaultValue: hex('#f3e6ff') },
      { name: 'deep', type: 'vec3<f32>', defaultValue: hex('#1f8fb8') },
      { name: 'shallow', type: 'vec3<f32>', defaultValue: hex('#6fe0e0') },
      { name: 'sunDir', type: 'vec3<f32>', defaultValue: TO_SUN },
      { name: 'sunColor', type: 'vec3<f32>', defaultValue: hex('#fff1c9') },
    ],
    needAlphaBlending: true,
    depthWrite: false,
    backFaceCulling: false,
  });
  const water = createDisc(engine, { radius: 1, tessellation: 96 });
  water.material = waterMat;
  water.rotation.x = Math.PI / 2;
  addMesh(water, { cast: false, receive: false });

  // ---------- grama ----------
  const GRASS_BLADES = 240000;
  const GRASS_RADIUS = 83;
  const GRASS_FADE = [58, 85]; // começa a encolher / some de vez (m da câmera)
  const grassMat = createShaderMaterial({
    vertexSource: GRASS_WGSL,
    fragmentSource: GRASS_WGSL,
    attributes: ['position'],
    uniforms: [
      'viewProjection', 'cameraPosition', ...fogUniforms, ...TERRAIN_UNIFORMS,
      { name: 'grassArea', type: 'vec4<f32>', defaultValue: [GRASS_FADE[0], 1, GRASS_FADE[1], 0] }, // fade, vento, fade
      { name: 'center', type: 'vec4<f32>', defaultValue: [0, 0, 0, 0] }, // w = tempo
      { name: 'player', type: 'vec4<f32>', defaultValue: [0, 0, 0, 0] },
      { name: 'light', type: 'vec4<f32>', defaultValue: [1, 0.45, 0, 0] }, // sol, ambiente
      { name: 'low', type: 'vec3<f32>', defaultValue: hex('#3f9a4a') },
      { name: 'tip', type: 'vec3<f32>', defaultValue: hex('#b3dc7c') },
    ],
    backFaceCulling: false,
  });
  // folha: três segmentos afinando até a ponta
  const blade = (() => {
    const w = 0.08, pos = [], idx = [];
    for (let i = 0; i < 3; i++) {
      const y = i / 3, half = w * (1 - y * 0.75);
      pos.push(-half, y, 0, half, y, 0);
    }
    pos.push(0, 1, 0);
    for (let i = 0; i < 2; i++) { const a = i * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
    idx.push(4, 5, 6);
    return createMeshFromData(engine, 'blade', new Float32Array(pos), new Float32Array(pos.length).fill(0), new Uint32Array(idx));
  })();
  blade.material = grassMat;
  {
    const matrices = new Float32Array(GRASS_BLADES * 16);
    const colors = new Float32Array(GRASS_BLADES * 4);
    for (let i = 0; i < GRASS_BLADES; i++) {
      const h = 0.22 + Math.random() ** 2 * 0.4;
      // sorteio uniforme no disco do mapa
      const a = Math.random() * TAU, d = Math.sqrt(Math.random()) * GRASS_RADIUS;
      writeMatrix(matrices, i, Math.cos(a) * d, 0, Math.sin(a) * d, 1, h, 1, Math.random() * TAU);
      // a folha também tomba um pouco para um lado qualquer
      const lean = (Math.random() - 0.5) * 0.5;
      matrices[i * 16 + 4] = lean * Math.cos(i);
      matrices[i * 16 + 6] = lean * Math.sin(i);
      const v = 0.8 + Math.random() * 0.35;
      colors.set([v * (0.9 + Math.random() * 0.2), v, v * (0.85 + Math.random() * 0.2), 1], i * 4);
    }
    setThinInstances(blade, matrices, GRASS_BLADES);
    setThinInstanceColors(blade, colors);
  }
  addMesh(blade, { cast: false, receive: false });

  // ---------- borboletas ----------
  const BUTTERFLIES = 48;
  const butterflyMat = createShaderMaterial({
    vertexSource: BUTTERFLY_WGSL,
    fragmentSource: BUTTERFLY_WGSL,
    attributes: ['position', 'uv'],
    uniforms: [
      'viewProjection', 'cameraPosition', ...fogUniforms,
      { name: 'time', type: 'vec4<f32>', defaultValue: [0, 0, 0, 0] },
      { name: 'light', type: 'vec4<f32>', defaultValue: [1, 0, 0, 0] },
    ],
    backFaceCulling: false,
  });
  // asa direita (asa de cima na frente, de baixo atrás); a esquerda é o espelho; corpinho no meio
  const butterflyMesh = (() => {
    const outline = [
      [0.04, 0.03], [0.2, 0.2], [0.38, 0.32], [0.5, 0.28], [0.52, 0.14], [0.42, 0.02],
      [0.36, -0.06], [0.34, -0.2], [0.24, -0.3], [0.12, -0.27], [0.04, -0.1],
    ];
    const pos = [], uv = [], idx = [];
    for (const side of [1, -1]) {
      const root = pos.length / 3;
      pos.push(side * 0.001, 0, 0); uv.push(0, 0);
      outline.forEach(([x, z], i) => { pos.push(side * x, 0, z); uv.push(1, i / outline.length); });
      for (let i = 1; i < outline.length; i++) idx.push(root, root + i, root + i + 1);
    }
    const body = pos.length / 3;
    for (const [x, y, z] of [[0, 0.02, 0.16], [0.025, 0, 0.02], [0, 0.02, -0.22], [-0.025, 0, 0.02], [0, -0.02, 0.02]]) { pos.push(x, y, z); uv.push(-1, 0); }
    idx.push(body, body + 1, body + 2, body, body + 2, body + 3, body, body + 4, body + 2);
    const s = 0.8;
    const positions = new Float32Array(pos.map((v) => v * s));
    return createMeshFromData(engine, 'butterfly', positions, new Float32Array(positions.length), new Uint32Array(idx), new Float32Array(uv));
  })();
  butterflyMesh.material = butterflyMat;
  const butterflyColors = ['#ffb3d9', '#b9a6ff', '#8fd8ff', '#ffe08a', '#ffc2a1', '#a8f0c6', '#ff9ec4'].map(hex);
  const butterflyMatrices = new Float32Array(BUTTERFLIES * 16);
  const butterflyInstColors = new Float32Array(BUTTERFLIES * 4);
  const butterflies = Array.from({ length: BUTTERFLIES }, (_, i) => {
    butterflyInstColors.set([...butterflyColors[i % butterflyColors.length], Math.random()], i * 4);
    return { x: 0, y: 0, z: 0, tx: 0, tz: 0, heading: Math.random() * TAU, alt: 1, baseAlt: 1.1 + Math.random() * 1.8, timer: 0, phase: Math.random() * TAU, size: 0.8 + Math.random() * 0.5 };
  });
  for (let i = 0; i < BUTTERFLIES; i++) parkMatrix(butterflyMatrices, i);
  setThinInstances(butterflyMesh, butterflyMatrices, BUTTERFLIES);
  setThinInstanceColors(butterflyMesh, butterflyInstColors);
  addMesh(butterflyMesh, { cast: false, receive: false });

  // nascem em volta do unicórnio, longe o bastante para não aparecerem do nada na frente dele
  function placeButterfly(b, minD, maxD) {
    const a = Math.random() * TAU, d = minD + Math.random() * (maxD - minD);
    b.x = player.pos.x + Math.cos(a) * d;
    b.z = player.pos.z + Math.sin(a) * d;
    b.alt = b.baseAlt;
    b.y = terrainHeight(b.x, b.z) + b.alt;
    b.timer = 0;
  }
  let butterfliesPlaced = false;
  function updateButterflies(dt) {
    if (!butterfliesPlaced) {
      butterfliesPlaced = true;
      for (const b of butterflies) placeButterfly(b, 4, 28);
    }
    // na chuva elas somem para se abrigar
    const show = clamp(1 - weather.intensity * 1.6, 0, 1);
    setMeshVisible(butterflyMesh, show > 0.02);
    if (show <= 0.02) return;
    const p = player.pos;
    butterflies.forEach((b, i) => {
      const fromPlayer = Math.hypot(b.x - p.x, b.z - p.z);
      if (fromPlayer > 38) placeButterfly(b, 20, 30);
      const scared = fromPlayer < 3.2 && Math.abs(b.y - p.y - 1.2) < 2.5;
      b.timer -= dt;
      if (scared) {
        // foge para longe do unicórnio e sobe
        const ax = b.x - p.x, az = b.z - p.z, l = Math.hypot(ax, az) || 1;
        b.tx = b.x + (ax / l) * 8;
        b.tz = b.z + (az / l) * 8;
        b.timer = 1.5;
        b.alt = Math.min(b.alt + dt * 3, b.baseAlt + 3);
      } else if (b.timer <= 0) {
        // passeia: escolhe um ponto ali perto, de vez em quando
        b.tx = b.x + (Math.random() - 0.5) * 10;
        b.tz = b.z + (Math.random() - 0.5) * 10;
        b.timer = 1.5 + Math.random() * 3;
      }
      if (!scared) b.alt += (b.baseAlt - b.alt) * (1 - Math.exp(-0.8 * dt));
      const want = Math.atan2(b.tx - b.x, b.tz - b.z);
      let diff = Math.atan2(Math.sin(want - b.heading), Math.cos(want - b.heading));
      // zigue-zague de borboleta
      diff += Math.sin(elapsedTotal * 3.1 + b.phase) * 0.6;
      b.heading += diff * (1 - Math.exp(-(scared ? 6 : 2.5) * dt));
      const speed = scared ? 4.5 : 1.7;
      b.x += Math.sin(b.heading) * speed * dt;
      b.z += Math.cos(b.heading) * speed * dt;
      const ground = Math.max(terrainHeight(b.x, b.z), waterLevelAt(b.x, b.z));
      b.y += (ground + b.alt + Math.sin(elapsedTotal * 2.3 + b.phase) * 0.25 - b.y) * (1 - Math.exp(-4 * dt));
      const s = b.size * show;
      writeMatrix(butterflyMatrices, i, b.x, b.y, b.z, s, s, s, b.heading);
    });
    setThinInstances(butterflyMesh, butterflyMatrices, BUTTERFLIES);
    setShaderUniform(butterflyMat, 'time', [elapsedTotal, 0, 0, 0]);
    setShaderUniform(butterflyMat, 'light', [lerp(1, 0.55, weather.intensity), 0, 0, 0]);
  }

  const setRelief = (material) => {
    const hills = [...relief.hills, { x: 0, z: 0, h: 0, s: 1 }, { x: 0, z: 0, h: 0, s: 1 }];
    const lake = relief.lake ?? { x: 0, z: 0, r: 0, level: -100 };
    setShaderUniform(material, 'relief', [relief.a, relief.b, relief.fx, relief.fz]);
    setShaderUniform(material, 'phase', [relief.px, relief.pz, relief.lake ? 1 : 0, 0]);
    setShaderUniform(material, 'lake', [lake.x, lake.z, lake.r, lake.level]);
    for (let i = 0; i < 3; i++) setShaderUniform(material, `hill${i}`, [hills[i].x, hills[i].z, hills[i].h, hills[i].s]);
  };

  // ---------- torres, árvores, flores (instâncias) ----------
  const instanced = (mesh, material, capacity, withColors) => {
    mesh.material = material;
    const matrices = new Float32Array(capacity * 16);
    for (let i = 0; i < capacity; i++) parkMatrix(matrices, i);
    setThinInstances(mesh, matrices, capacity);
    mesh.boundMin = [-WORLD_RADIUS, -5, -WORLD_RADIUS];
    mesh.boundMax = [WORLD_RADIUS, 30, WORLD_RADIUS];
    const colors = withColors ? new Float32Array(capacity * 4).fill(1) : null;
    if (colors) setThinInstanceColors(mesh, colors);
    return { mesh, matrices, colors, capacity };
  };
  // torres de "bolo": massa colorida e cobertura branca brilhante
  const pillarColors = ['#ffb3d1', '#b3e5ff', '#d9b3ff', '#fff0a8'].map(linear);
  const pillarBodies = instanced(createCylinder(engine, { height: 1, diameterTop: 2, diameterBottom: 2.16, tessellation: 40 }),
    pbr('#ffffff', { rough: 0.55 }), MAX_PILLARS, true);
  const frostingMat = pbr('#ffffff', { rough: 0.5 });
  setPbrClearCoat(frostingMat, { isEnabled: true, intensity: 0.35, roughness: 0.35 });
  const pillarCaps = instanced(createCylinder(engine, { height: 0.25, diameter: 3.56, tessellation: 40 }), frostingMat, MAX_PILLARS, false);
  const trunks = instanced(createCylinder(engine, { height: 2.2, diameterTop: 0.5, diameterBottom: 0.7, tessellation: 8 }), pbr('#8a5a3c', { rough: 0.95 }), MAX_TREES, false);
  // o icosaedro do Babylon tem raio ≈ 1,9 × size: 0,84 dá a copa de 1,6 m do original
  const leafMat = pbr('#ffffff', { rough: 0.7 });
  setPbrSheen(leafMat, { isEnabled: true, color: [0.9, 1, 0.7], roughness: 0.6, intensity: 0.3 });
  const roundLeaves = instanced(createPolyhedron(engine, { type: 3, size: 0.84 }), leafMat, MAX_TREES, true);
  const pineLeaves = instanced(createCylinder(engine, { height: 3.4, diameterTop: 0, diameterBottom: 3, tessellation: 8 }), leafMat, MAX_TREES, true);
  const leafColors = ['#5fbf6a', '#79d17a', '#4fae73', '#8fd68a', '#f7a8c8'].map(linear);
  const flowers = instanced(createSphere(engine, { segments: 6, diameter: 0.3 }), pbr('#ffffff', { rough: 0.6, emissive: [0.03, 0.03, 0.03] }), FLOWER_COUNT, true);
  const flowerColors = ['#ff8fab', '#ffd36b', '#ffffff', '#b69cff', '#7ecbff'].map(linear);
  for (const inst of [pillarBodies, pillarCaps, trunks, roundLeaves, pineLeaves]) addMesh(inst.mesh);
  addMesh(flowers.mesh, { cast: false });

  // ---------- pastéis ----------
  // massa dourada, com o brilho de fritura de uma camada de verniz
  const pastelMat = pbr('#f2b84b', { rough: 0.55, emissive: linear('#6a3d00').map((v) => v * 0.25), doubleSided: true });
  setPbrClearCoat(pastelMat, { isEnabled: true, intensity: 0.35, roughness: 0.35 });
  const haloMat = glowMaterial(hex('#ffd77a'), 0.45, 2.5);
  const beamMat = glowMaterial(hex('#ffe08a'), 0.16, 1.5, 14);
  const pastelGeo = pastelGeometry();
  const pastelPool = [];
  for (let i = 0; i < MAX_PASTELS; i++) {
    const group = createTransformNode(`pastel${i}`);
    const spin = createTransformNode(`pastelSpin${i}`);
    const link = (child, parent) => { child.parent = parent; parent.children.push(child); };
    link(spin, group);
    const body = createMeshFromData(engine, `pastelBody${i}`, pastelGeo.positions, pastelGeo.normals, pastelGeo.indices);
    body.material = pastelMat;
    body.receiveShadows = true;
    link(body, spin);
    const halo = createSphere(engine, { segments: 16, diameter: 2.4 });
    halo.material = haloMat;
    link(halo, group);
    const beam = createCylinder(engine, { height: 14, diameterTop: 0.3, diameterBottom: 0.8, tessellation: 12 });
    beam.material = beamMat;
    beam.position.y = 7;
    link(beam, group);
    shadowCasters.push(body);
    addToScene(scene, group);
    pastelPool.push({ group, spin });
  }

  // ---------- nuvens ----------
  const cloudMat = pbr('#ffffff', { rough: 1, emissive: [0.22, 0.22, 0.24] });
  const cloudPuffs = [];
  const clouds = [];
  for (let i = 0; i < 16; i++) {
    const cloud = { x: (rand() - 0.5) * 220, y: 32 + rand() * 18, z: (rand() - 0.5) * 220, puffs: [] };
    const puffs = 3 + Math.floor(rand() * 3);
    for (let j = 0; j < puffs; j++) {
      cloud.puffs.push({ dx: j * 2.2 - puffs, dy: rand() * 1.2, dz: (rand() - 0.5) * 2, s: 1.6 + rand() * 1.6, ry: rand() * TAU });
      cloudPuffs.push(cloud.puffs.at(-1));
    }
    clouds.push(cloud);
  }
  const cloudInst = instanced(createPolyhedron(engine, { type: 3, size: 0.53 }), cloudMat, cloudPuffs.length, false);
  addMesh(cloudInst.mesh, { cast: false, receive: false });
  function updateClouds(dt) {
    let k = 0;
    for (const c of clouds) {
      c.x += dt * 1.5;
      if (c.x > 120) c.x = -120;
      for (const p of c.puffs) writeMatrix(cloudInst.matrices, k++, c.x + p.dx, c.y + p.dy, c.z + p.dz, p.s, p.s, p.s, p.ry);
    }
    setThinInstances(cloudInst.mesh, cloudInst.matrices, cloudInst.capacity);
  }

  // ---------- unicórnio ----------
  // unicórnio do modelo 3D; se o arquivo não carregar, usa o esculpido
  const unicornDeps = { engine, scene, pbr, linear, shadowCasters, terrainHeight, WALK_SPEED, RUN_SPEED, SWIM_SLOWDOWN };
  const unicorn = await createUnicornModel(unicornDeps).catch((err) => {
    console.warn('Modelo do unicórnio não carregou, usando o esculpido:', err);
    return createUnicorn(unicornDeps);
  });

  // ondinha em volta do unicórnio quando ele nada
  const rippleMat = mat('#ffffff', { alpha: 0.6, emissiveColor: [1, 1, 1], disableLighting: true });
  const ripple = createTorus(engine, { diameter: 2.45, thickness: 0.12, tessellation: 40 });
  ripple.material = rippleMat;
  addMesh(ripple, { cast: false, receive: false });

  // ---------- chuva e faíscas (instâncias atualizadas a cada quadro) ----------
  const RAIN_DROPS = 2000;
  const RAIN_BOX = 32;    // meia largura da área de chuva em volta do jogador
  const RAIN_HEIGHT = 30;
  const rainMat = mat('#dbe7ff', { alpha: 0.35, emissiveColor: hex('#c9d8f5'), disableLighting: true });
  const rain = instanced(createCylinder(engine, { height: 0.7, diameter: 0.035, tessellation: 4 }), rainMat, RAIN_DROPS, false);
  addMesh(rain.mesh, { cast: false, receive: false });
  const drops = Array.from({ length: RAIN_DROPS }, () => ({
    x: (Math.random() * 2 - 1) * RAIN_BOX, y: Math.random() * RAIN_HEIGHT, z: (Math.random() * 2 - 1) * RAIN_BOX,
    speed: 22 + Math.random() * 10,
  }));

  const sparkMat = mat('#ffffff', { emissiveColor: [0.9, 0.9, 0.9] });
  const sparkInst = instanced(createSphere(engine, { segments: 4, diameter: 0.22 }), sparkMat, MAX_SPARKS, true);
  addMesh(sparkInst.mesh, { cast: false, receive: false });
  const sparks = [];
  let sparkSlot = 0;

  setShadowTaskCasterMeshes(sun.shadowGenerator, shadowCasters);

  // ---------- mapa (sorteado a cada partida) ----------
  let pillars = [];
  let trees = [];
  let pastels = [];

  function buildTerrain() {
    const edgeColor = toLinear(hex('#a9d59a'));
    const sand = toLinear(hex('#e8d9a8'));
    const hue = 0.25 + rand() * 0.05;
    const lake = relief.lake;
    const step = SIZE / GRID, e = 0.5;
    for (let r = 0, i = 0; r <= GRID; r++) {
      for (let c = 0; c <= GRID; c++, i++) {
        const x = -SIZE / 2 + c * step, z = -SIZE / 2 + r * step;
        const y = terrainHeight(x, z);
        terrainPos.set([x, y, z], i * 3);
        // normal pela inclinação do relevo
        const nx = terrainHeight(x - e, z) - terrainHeight(x + e, z);
        const nz = terrainHeight(x, z - e) - terrainHeight(x, z + e);
        const len = Math.hypot(nx, 2 * e, nz);
        terrainNor.set([nx / len, (2 * e) / len, nz / len], i * 3);
        let col = hsl(hue + (rand() - 0.5) * 0.04, 0.55, 0.5 + (rand() - 0.5) * 0.05 + Math.min(y, 6) * 0.008);
        const d = Math.hypot(x, z);
        if (d > 82) col = mix(col, edgeColor, Math.min((d - 82) / 12, 1));
        if (lake && y < lake.level + 0.4) col = mix(col, sand, Math.min((lake.level + 0.4 - y) / 0.6, 1));
        terrainCol.set([col[0], col[1], col[2], 1], i * 4);
      }
    }
    if (!terrain) {
      terrain = createMeshFromData(engine, 'terrain', terrainPos, terrainNor, terrainIdx, undefined, undefined, undefined, terrainCol);
      terrain.material = terrainMat;
      addMesh(terrain, { cast: false });
    } else {
      updateMeshPositions(engine, terrain, terrainPos);
      updateMeshNormals(engine, terrain, terrainNor);
      updateMeshColors(engine, terrain, terrainCol);
    }
  }

  function buildWorld(seed) {
    rand = mulberry32(seed);
    console.info(`Mapa: ?seed=${seed}`);
    pillars = [];
    trees = [];

    // relevo
    Object.assign(relief, {
      a: 0.6 + rand() * 1.2, b: 0.2 + rand() * 0.7,
      fx: 0.035 + rand() * 0.035, fz: 0.035 + rand() * 0.035,
      px: rand() * TAU, pz: rand() * TAU,
      hills: [],
    });
    for (let i = 0; i < 3; i++) {
      const a = rand() * TAU, d = 25 + rand() * 45;
      relief.hills.push({ x: Math.cos(a) * d, z: Math.sin(a) * d, h: 3 + rand() * 4, s: 200 + rand() * 250 });
    }

    // lago longe do centro e dos morros
    relief.lake = null;
    for (let tries = 0; tries < 200; tries++) {
      const a = rand() * TAU, d = 28 + rand() * 35, r = 10 + rand() * 6;
      const x = Math.cos(a) * d, z = Math.sin(a) * d;
      if (relief.hills.some((hl) => Math.hypot(x - hl.x, z - hl.z) < r + 22)) continue;
      // a água fica um pouco abaixo do ponto mais baixo da borda, para não vazar
      let edge = Infinity;
      for (let i = 0; i < 48; i++) {
        const b = (i / 48) * TAU;
        edge = Math.min(edge, terrainHeight(x + Math.cos(b) * (r + 6), z + Math.sin(b) * (r + 6)));
      }
      relief.lake = { x, z, r, level: edge - 0.4 };
      break;
    }

    buildTerrain();

    if (relief.lake) {
      const { x, z, r, level } = relief.lake;
      water.position.set(x, level, z);
      water.scaling.set(r + 6, r + 6, 1);
      setShaderUniform(waterMat, 'params', [0, r + 6, x, z]);
    }
    setMeshVisible(water, !!relief.lake);
    setRelief(grassMat);

    // sorteia lugares que não encostam uns nos outros
    const spots = [{ x: 0, z: 0, r: 8 }];
    const freeSpot = (minD, maxD, clearance) => {
      for (let tries = 0; tries < 400; tries++) {
        const a = rand() * TAU, d = minD + rand() * (maxD - minD);
        const x = Math.cos(a) * d, z = Math.sin(a) * d;
        if (spots.every((s) => Math.hypot(x - s.x, z - s.z) > s.r + clearance)) {
          spots.push({ x, z, r: clearance });
          return { x, z };
        }
      }
      return null;
    };
    const pastelSpots = [];

    // um pastel boiando no meio do lago, para pegar nadando
    if (relief.lake) {
      const { x, z, r, level } = relief.lake;
      spots.push({ x, z, r: r + 8 });
      pastelSpots.push({ x, z, y: level + 0.8 });
    }

    // pastel no topo do morro mais alto
    const hill = relief.hills.reduce((a, b) => (b.h > a.h ? b : a));
    spots.push({ x: hill.x, z: hill.z, r: 5 });
    pastelSpots.push({ x: hill.x, z: hill.z, y: terrainHeight(hill.x, hill.z) + 1.2 });

    // torres em escadinha, com um pastel no topo da última
    for (const steps of [4, 3, 2, 1]) {
      const center = freeSpot(20, 72, 9);
      if (!center) continue;
      const a0 = rand() * TAU;
      const dir = rand() < 0.5 ? 1 : -1;
      const spots2 = [];
      for (let i = 0; i < steps; i++) {
        // degraus em volta do centro, a ~5 m um do outro
        const a = a0 + dir * i * 1.1;
        spots2.push(steps === 1 ? center : { x: center.x + Math.cos(a) * 5, z: center.z + Math.sin(a) * 5 });
      }
      const base = Math.max(...spots2.map((s) => terrainHeight(s.x, s.z)));
      spots2.forEach(({ x, z }, i) => {
        const r = 1.7;
        const top = base + 1.3 * (i + 1) + rand() * 0.3;
        const bottom = terrainHeight(x, z) - 1;
        const k = pillars.length;
        writeMatrix(pillarBodies.matrices, k, x, (top + bottom) / 2, z, r, top - bottom, r);
        pillarBodies.colors.set([...pillarColors[i % pillarColors.length], 1], k * 4);
        writeMatrix(pillarCaps.matrices, k, x, top - 0.1, z);
        pillars.push({ x, z, r, top });
      });
      const last = pillars[pillars.length - 1];
      pastelSpots.push({ x: last.x, z: last.z, y: last.top + 1.2 });
    }
    for (let k = pillars.length; k < MAX_PILLARS; k++) { parkMatrix(pillarBodies.matrices, k); parkMatrix(pillarCaps.matrices, k); }

    // árvores
    const addTree = (x, z) => {
      if (trees.length >= MAX_TREES) return;
      const k = trees.length;
      const y = terrainHeight(x, z);
      const s = 0.8 + rand() * 0.6;
      writeMatrix(trunks.matrices, k, x, y + 1.1 * s, z, s);
      const pine = rand() < 0.4;
      const color = leafColors[Math.floor(rand() * leafColors.length)];
      const ry = rand() * Math.PI;
      writeMatrix(roundLeaves.matrices, k, x, y + 3.0 * s, z, pine ? 0 : s, pine ? 0 : s, pine ? 0 : s, ry);
      writeMatrix(pineLeaves.matrices, k, x, y + 3.4 * s, z, pine ? s : 0, pine ? s : 0, pine ? s : 0, ry);
      roundLeaves.colors.set([...color, 1], k * 4);
      pineLeaves.colors.set([...color, 1], k * 4);
      trees.push({ x, z, r: 0.4 * s });
    };

    // bosque fechado escondendo um pastel, com uma entrada só
    const grove = freeSpot(30, 75, 8);
    if (grove) {
      const gap = Math.floor(rand() * 12);
      for (let i = 0; i < 12; i++) {
        if (i === gap) continue;
        const a = (i / 12) * TAU;
        addTree(grove.x + Math.cos(a) * 4.5, grove.z + Math.sin(a) * 4.5);
      }
      pastelSpots.push({ x: grove.x, z: grove.z, y: terrainHeight(grove.x, grove.z) + 1.2 });
    }

    // o resto fica no chão, e alguns lá no alto, só para quem voa
    while (pastelSpots.length < 15) {
      const s = freeSpot(12, 78, 6);
      if (!s) break;
      const high = pastelSpots.length >= 12;
      pastelSpots.push({ x: s.x, z: s.z, y: terrainHeight(s.x, s.z) + (high ? 9 + rand() * 4 : 1.2) });
    }

    let placed = 0;
    for (let tries = 0; placed < 130 && tries < 5000; tries++) {
      const a = rand() * TAU, d = 10 + rand() * 70;
      const x = Math.cos(a) * d, z = Math.sin(a) * d;
      if (spots.some((s) => Math.hypot(x - s.x, z - s.z) < s.r - 2.5)) continue;
      if (pillars.some((p) => Math.hypot(x - p.x, z - p.z) < p.r + 3)) continue;
      if (trees.some((t) => Math.hypot(x - t.x, z - t.z) < 3)) continue;
      addTree(x, z);
      placed++;
    }
    for (let k = trees.length; k < MAX_TREES; k++) {
      for (const inst of [trunks, roundLeaves, pineLeaves]) parkMatrix(inst.matrices, k);
    }

    // flores
    for (let i = 0; i < FLOWER_COUNT; i++) {
      let x, z;
      do {
        const a = rand() * TAU, d = Math.sqrt(rand()) * 80;
        x = Math.cos(a) * d;
        z = Math.sin(a) * d;
      } while (waterLevelAt(x, z) > terrainHeight(x, z)); // nada de flor debaixo d'água
      writeMatrix(flowers.matrices, i, x, terrainHeight(x, z) + 0.12, z);
      flowers.colors.set([...flowerColors[i % flowerColors.length], 1], i * 4);
    }

    for (const inst of [pillarBodies, pillarCaps, trunks, roundLeaves, pineLeaves, flowers]) {
      setThinInstances(inst.mesh, inst.matrices, inst.capacity);
      if (inst.colors) setThinInstanceColors(inst.mesh, inst.colors);
    }

    // pastéis
    const flavors = [...FLAVORS].sort(() => rand() - 0.5);
    pastels = pastelSpots.slice(0, MAX_PASTELS).map((s, i) => {
      const p = { ...s, ...pastelPool[i], phase: i * 1.7, collected: false, flavor: flavors[i % flavors.length] };
      p.group.position.set(p.x, p.y, p.z);
      setMeshVisible(p.group, true);
      return p;
    });
    for (let i = pastels.length; i < MAX_PASTELS; i++) setMeshVisible(pastelPool[i].group, false);
  }

  // ---------- estado do jogador ----------
  const player = {
    pos: { x: 0, y: 0, z: 0 },
    vel: { x: 0, y: 0, z: 0 },
    heading: 0,
    onGround: true,
    coyote: 0,
    jumpBuffer: 0,
    energy: FLY_TIME,
    flying: false,
    flapTimer: 0,
    tiredWarned: false,
    swimming: false,
  };

  const cam = { yaw: Math.PI, pitch: 0.35, dist: 10, target: { x: 0, y: 0, z: 0 } };

  // ---------- entrada ----------
  const keys = {};

  addEventListener('keydown', (e) => {
    if (['Space', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(e.code)) e.preventDefault();
    if (e.repeat) return;
    keys[e.code] = true;
    if (e.code === 'Space' && state === 'playing') player.jumpBuffer = 0.12;
    if (e.code === 'KeyM') setMuted(!muted);
    if (e.code === 'KeyP' || e.code === 'Escape') togglePause();
  });
  addEventListener('keyup', (e) => { keys[e.code] = false; });
  addEventListener('blur', () => { for (const k in keys) keys[k] = false; });

  // O Babylon é "mão esquerda": em relação ao Three, o giro na tela fica espelhado,
  // por isso o arrasto soma no yaw em vez de subtrair.
  let dragging = false;
  canvas.addEventListener('pointerdown', (e) => {
    dragging = true;
    canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener('pointerup', () => { dragging = false; });
  canvas.addEventListener('pointermove', (e) => {
    if (!dragging) return;
    cam.yaw += e.movementX * 0.005;
    cam.pitch = clamp(cam.pitch + e.movementY * 0.004, 0.05, 1.2);
  });
  canvas.addEventListener('wheel', (e) => {
    cam.dist = clamp(cam.dist + e.deltaY * 0.01, 5, 18);
  }, { passive: true });

  // ---------- controle (GameSir, Xbox, PlayStation...) ----------
  // Com mapeamento "standard" os botões seguem o layout Xbox:
  // 0 A, 1 B, 2 X, 3 Y, 4 LB, 5 RB, 6 LT, 7 RT, 9 Start, 10 L3, 12-15 direcional
  const DEADZONE = 0.18;
  const pad = { moveX: 0, moveY: 0, lookX: 0, lookY: 0, jump: false, run: false, camLeft: false, camRight: false };
  const padPrev = new Map();

  const deadzone = (v) => (Math.abs(v) < DEADZONE ? 0 : (v - Math.sign(v) * DEADZONE) / (1 - DEADZONE));
  // O controle em uso é o que recebeu input por último (o GameSir com dongle às vezes aparece
  // como dois aparelhos, e pode haver outro controle pareado ao mesmo tempo).
  const activePad = () => {
    let best = null;
    for (const g of navigator.getGamepads()) if (g?.connected && (!best || g.timestamp > best.timestamp)) best = g;
    return best;
  };
  // Chrome/Edge: vibrationActuator; Firefox: hapticActuators. Controles genéricos não têm nenhum.
  const canRumble = (g) => !!(g?.vibrationActuator || g?.hapticActuators?.length);

  addEventListener('gamepadconnected', (e) => {
    const name = e.gamepad.id.replace(/\(.*\)/g, '').trim();
    showToast(`🎮 Controle conectado: ${name}${canRumble(e.gamepad) ? '' : ' (sem vibração neste navegador)'}`);
  });
  addEventListener('gamepaddisconnected', () => showToast('🎮 Controle desconectado'));

  function pollGamepad() {
    const gp = activePad();
    if (!gp) {
      Object.assign(pad, { moveX: 0, moveY: 0, lookX: 0, lookY: 0, jump: false, run: false, camLeft: false, camRight: false });
      return;
    }
    const pressed = (i) => !!gp.buttons[i]?.pressed;
    const prev = padPrev.get(gp.index) ?? [];
    const justPressed = (i) => pressed(i) && !prev[i];
    pad.moveX = deadzone(gp.axes[0] ?? 0) + (pressed(15) ? 1 : 0) - (pressed(14) ? 1 : 0);
    pad.moveY = -deadzone(gp.axes[1] ?? 0) + (pressed(12) ? 1 : 0) - (pressed(13) ? 1 : 0);
    pad.lookX = deadzone(gp.axes[2] ?? 0);
    pad.lookY = deadzone(gp.axes[3] ?? 0);
    pad.jump = pressed(0) || pressed(1);
    pad.run = pressed(2) || pressed(10) || (gp.buttons[7]?.value ?? 0) > 0.3;
    pad.camLeft = pressed(4);
    pad.camRight = pressed(5);

    if (state === 'playing' && (justPressed(0) || justPressed(1))) player.jumpBuffer = 0.12;
    if (justPressed(9) && (state === 'playing' || state === 'paused')) togglePause();
    else if (justPressed(0) && state === 'paused') togglePause();
    // A ou Start começa a partida; na vitória espera um pouco para não reiniciar sem querer
    else if ((justPressed(0) || justPressed(9)) && (state === 'menu' || (state === 'won' && elapsedTotal - wonAt > 1.5))) startGame();
    padPrev.set(gp.index, gp.buttons.map((b) => b.pressed));
  }

  // strong = motor grave (pancada), weak = motor agudo (zumbido)
  function rumble(strong, ms, weak = strong) {
    const gp = activePad();
    if (!gp) return;
    try {
      const act = gp.vibrationActuator;
      if (act) {
        // alguns controles só anunciam "trigger-rumble" (que também vibra os motores do cabo)
        const effects = act.effects;
        const type = !effects || effects.includes('dual-rumble') ? 'dual-rumble' : effects.includes('trigger-rumble') ? 'trigger-rumble' : null;
        if (type) act.playEffect(type, { duration: ms, strongMagnitude: strong, weakMagnitude: weak, leftTrigger: 0, rightTrigger: 0 })?.catch(() => {});
        return;
      }
      gp.hapticActuators?.[0]?.pulse?.(Math.max(strong, weak), ms)?.catch?.(() => {});
    } catch { /* controle sem vibração */ }
  }

  // ---------- partidas ----------
  let score = 0;
  let elapsed = 0;
  let elapsedTotal = 0;
  let mapUsed = false;
  let wonAt = 0;

  function startGame() {
    ensureAudio();
    // o mapa do menu serve para a primeira partida; depois, cada partida sorteia um novo
    if (mapUsed) buildWorld(randomSeed());
    mapUsed = true;
    state = 'playing';
    score = 0;
    elapsed = 0;
    Object.assign(player.pos, { x: 0, y: terrainHeight(0, 0), z: 0 });
    Object.assign(player.vel, { x: 0, y: 0, z: 0 });
    player.heading = 0;
    player.energy = FLY_TIME;
    player.flying = false;
    player.swimming = false;
    player.swamOnce = false;
    cam.yaw = Math.PI;
    Object.assign(cam.target, { x: 0, y: player.pos.y + 1.8, z: 0 });
    $('count').textContent = '0';
    $('total').textContent = pastels.length;
    // às vezes a partida já começa debaixo de chuva (?chuva na URL força)
    setRaining(new URLSearchParams(location.search).has('chuva') || Math.random() < 0.2, false);
    weather.intensity = weather.raining ? 1 : 0;
    for (const id of ['menu', 'win', 'pause']) $(id).classList.add('hidden');
    for (const id of ['hud', 'compass', 'help']) $(id).classList.remove('hidden');
    syncAudio();
  }

  function pauseGame() {
    if (state !== 'playing') return;
    state = 'paused';
    for (const k in keys) keys[k] = false;
    $('pause').classList.remove('hidden');
    syncAudio();
  }

  function togglePause() {
    if (state === 'playing') pauseGame();
    else if (state === 'paused') {
      state = 'playing';
      $('pause').classList.add('hidden');
      syncAudio();
    }
  }

  function winGame() {
    state = 'won';
    wonAt = elapsedTotal;
    rumble(1, 600);
    sfx.win();
    const best = Number(localStorage.getItem('unimu-best')) || Infinity;
    if (elapsed < best) localStorage.setItem('unimu-best', elapsed);
    $('final-time').textContent = formatTime(elapsed);
    $('best').textContent = elapsed < best ? '🏆 Novo recorde!' : `Recorde: ${formatTime(best)}`;
    $('win').classList.remove('hidden');
    $('compass').classList.add('hidden');
  }

  // trocar de aba pausa o jogo e cala o som
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) pauseGame();
    syncAudio();
  });

  $('play').addEventListener('click', startGame);
  $('again').addEventListener('click', startGame);
  $('resume').addEventListener('click', togglePause);
  $('mute').addEventListener('click', () => setMuted(!muted));
  setMuted(muted);

  // ---------- clima: às vezes chove ----------
  const CLEAR = {
    skyTop: hex('#4fa8f0'), skyBottom: hex('#e9ddfb'), sunGlow: hex('#fff1c9'),
    cloud: hex('#ffffff'), sun: 2.2, hemi: 0.15, fogFar: 190, grass: [0.78, 0.42], wind: 1,
  };
  const STORM = {
    skyTop: hex('#6f7d93'), skyBottom: hex('#b9c0cf'), sunGlow: [0, 0, 0],
    cloud: hex('#8e96a6'), sun: 0.5, hemi: 0.2, fogFar: 110, grass: [0.35, 0.4], wind: 2.2,
  };
  const weather = { raining: false, intensity: 0, timer: 40 + Math.random() * 40, thunderIn: 10, flash: 0 };

  // próximo período: tempo bom dura mais que a chuva
  const scheduleWeather = () => {
    weather.timer = weather.raining ? 20 + Math.random() * 25 : 40 + Math.random() * 60;
  };

  function setRaining(on, announce) {
    weather.raining = on;
    scheduleWeather();
    if (announce) showToast(on ? 'Começou a chover! 🌧️' : 'A chuva passou ☀️');
  }

  const skyTop = [0, 0, 0], skyBottom = [0, 0, 0], sunGlow = [0, 0, 0];
  let lastW = -1;
  // a luz ambiente (IBL) do céu procedural é recalculada só a cada passo de 0,2 na chuva
  let envStep = 0, envBusy = false;
  function updateSkyEnvironment(w) {
    const step = Math.round(w * 5);
    if (step === envStep || envBusy) return;
    envStep = step;
    envBusy = true;
    const t = step / 5;
    const opts = Object.fromEntries(Object.keys(SKY_CLEAR).map((k) => [k, k === 'sunDirection' ? TO_SUN : lerp(SKY_CLEAR[k], SKY_STORM[k], t)]));
    setLightDiffuseColor(sun, computeProceduralSkySunColor(opts));
    updateProceduralSkyEnvironment(skyEnv, opts).catch(console.error).finally(() => { envBusy = false; });
  }
  function updateWeather(dt) {
    weather.timer -= dt;
    if (weather.timer <= 0) setRaining(!weather.raining, state === 'playing');
    weather.intensity = clamp(weather.intensity + (weather.raining ? dt : -dt) / 6, 0, 1);
    const w = weather.intensity;

    // céu, neblina e luz escurecem junto com a chuva
    if (w !== lastW) {
      lastW = w;
      mix(CLEAR.skyTop, STORM.skyTop, w, skyTop);
      mix(CLEAR.skyBottom, STORM.skyBottom, w, skyBottom);
      mix(CLEAR.sunGlow, STORM.sunGlow, w, sunGlow);
      setShaderVector3(skyMat, 'top', skyTop);
      setShaderVector3(skyMat, 'bottom', skyBottom);
      setShaderVector3(skyMat, 'sunColor', sunGlow);
      const fogEnd = lerp(CLEAR.fogFar, STORM.fogFar, w);
      scene.fog.color = fogForPbr(skyBottom);
      scene.fog.end = fogEnd;
      Object.assign(scene.clearColor, { r: skyBottom[0], g: skyBottom[1], b: skyBottom[2], a: 1 });
      for (const m of [grassMat, waterMat, butterflyMat]) {
        setShaderVector3(m, 'fogColor', skyBottom);
        setShaderUniform(m, 'fog', [70, fogEnd, 0, 0]);
      }
      setShaderVector3(waterMat, 'skyTop', skyTop);
      setShaderVector3(waterMat, 'skyBottom', skyBottom);
      setShaderVector3(waterMat, 'sunColor', sunGlow);
      const cloud = toLinear(mix(CLEAR.cloud, STORM.cloud, w));
      cloudMat.baseColorFactor = [...cloud, 1];
      setPbrEmissive(cloudMat, cloud.map((v) => v * 0.22));
      markMaterialUboDirty(cloudMat);
      setLightIntensity(sun, lerp(CLEAR.sun, STORM.sun, w));
      setShaderUniform(grassMat, 'light', [...mix(CLEAR.grass, STORM.grass, w).slice(0, 2), 0, 0]);
      setShaderUniform(grassMat, 'grassArea', [GRASS_FADE[0], lerp(CLEAR.wind, STORM.wind, w), GRASS_FADE[1], 0]);
      updateSkyEnvironment(w);
    }

    // trovão de vez em quando quando a chuva está forte
    weather.flash = Math.max(0, weather.flash - dt * 5);
    if (w > 0.8) {
      weather.thunderIn -= dt;
      if (weather.thunderIn <= 0) {
        weather.flash = 1;
        weather.thunderIn = 8 + Math.random() * 15;
        sfx.thunder();
      }
    }
    setLightIntensity(hemi, lerp(CLEAR.hemi, STORM.hemi, w) + weather.flash * 2.5);

    ensureRainSound();
    if (rainGain) rainGain.gain.value = w * 0.09;

    setMeshVisible(rain.mesh, w > 0.01);
    if (w <= 0.01) return;
    rainMat.alpha = 0.35 * w;
    markMaterialUboDirty(rainMat);
    // a área de chuva acompanha o jogador; gotas que passam do chão voltam lá para cima
    const active = Math.floor(RAIN_DROPS * w);
    const p = player.pos;
    for (let i = 0; i < RAIN_DROPS; i++) {
      const d = drops[i];
      d.y -= d.speed * dt;
      if (d.y < 0) d.y += RAIN_HEIGHT;
      if (i < active) writeMatrix(rain.matrices, i, p.x + d.x, p.y - 6 + d.y, p.z + d.z);
      else parkMatrix(rain.matrices, i);
    }
    setThinInstances(rain.mesh, rain.matrices, RAIN_DROPS);
  }

  // ---------- partículas ----------
  const SPARKLE = ['#ffd36b', '#ff8fab', '#b69cff', '#7ecbff', '#ffffff'].map(hex);
  const WATER_DROPS = ['#ffffff', '#c9f1ff', '#8fd8f0'].map(hex);

  function burst(origin, tints = SPARKLE, n = 40) {
    for (let i = 0; i < n; i++) {
      const slot = sparkSlot;
      sparkSlot = (sparkSlot + 1) % MAX_SPARKS;
      sparks[slot] = {
        x: origin.x, y: origin.y, z: origin.z,
        vx: (Math.random() - 0.5) * 6, vy: Math.random() * 6 + 2, vz: (Math.random() - 0.5) * 6,
        life: 1, size: 0.7 + Math.random() * 0.6,
      };
      sparkInst.colors.set([...tints[i % tints.length], 1], slot * 4);
    }
    setThinInstanceColors(sparkInst.mesh, sparkInst.colors);
  }

  function splash(origin, strength) {
    burst(origin, WATER_DROPS, 20 + Math.floor(strength * 40));
    sfx.splash(0.1 + strength * 0.3);
    // cair na água: quanto mais alto o mergulho, mais forte
    rumble(0.25 + strength * 0.6, 180 + strength * 220, 0.35 + strength * 0.4);
  }

  function updateSparks(dt) {
    for (let i = 0; i < MAX_SPARKS; i++) {
      const s = sparks[i];
      if (!s || s.life <= 0) { parkMatrix(sparkInst.matrices, i); continue; }
      s.life -= dt * 1.2;
      s.vy -= 9 * dt;
      s.x += s.vx * dt; s.y += s.vy * dt; s.z += s.vz * dt;
      writeMatrix(sparkInst.matrices, i, s.x, s.y, s.z, Math.max(s.life, 0) * s.size);
    }
    setThinInstances(sparkInst.mesh, sparkInst.matrices, MAX_SPARKS);
  }

  // ---------- física do jogador ----------
  function updatePlayer(dt) {
    const ix = (keys.KeyD || keys.ArrowRight ? 1 : 0) - (keys.KeyA || keys.ArrowLeft ? 1 : 0) + pad.moveX;
    const iz = (keys.KeyW || keys.ArrowUp ? 1 : 0) - (keys.KeyS || keys.ArrowDown ? 1 : 0) + pad.moveY;
    if (keys.KeyQ || pad.camLeft) cam.yaw -= dt * 2;
    if (keys.KeyE || pad.camRight) cam.yaw += dt * 2;
    cam.yaw += pad.lookX * dt * 2.5;
    cam.pitch = clamp(cam.pitch + pad.lookY * dt * 1.5, 0.05, 1.2);

    // direção relativa à câmera (direita = frente girada, no sistema de mão esquerda)
    const fx = -Math.sin(cam.yaw), fz = -Math.cos(cam.yaw);
    const rx = fz, rz = -fx;
    let mx = fx * iz + rx * ix, mz = fz * iz + rz * ix;
    // no analógico, inclinar pouco anda devagar
    const len = Math.hypot(mx, mz);
    if (len > 0) { mx /= len; mz /= len; }
    const speed = Math.min(len, 1) * (keys.ShiftLeft || keys.ShiftRight || pad.run ? RUN_SPEED : WALK_SPEED)
      * (player.swimming ? SWIM_SLOWDOWN : 1);
    const k = 1 - Math.exp(-(player.onGround ? 10 : player.swimming ? 4 : player.flying ? 6 : 3) * dt);
    player.vel.x += (mx * speed - player.vel.x) * k;
    player.vel.z += (mz * speed - player.vel.z) * k;

    if (len > 0) {
      const target = Math.atan2(mx, mz);
      let diff = target - player.heading;
      diff = Math.atan2(Math.sin(diff), Math.cos(diff));
      player.heading += diff * (1 - Math.exp(-12 * dt));
    }

    const p = player.pos;
    p.x += player.vel.x * dt;
    p.z += player.vel.z * dt;

    const r = Math.hypot(p.x, p.z);
    if (r > WORLD_RADIUS) { p.x *= WORLD_RADIUS / r; p.z *= WORLD_RADIUS / r; }

    // empurra para fora das torres (quando está abaixo do topo) e das árvores
    const pushOut = (o, minD) => {
      const dx = p.x - o.x, dz = p.z - o.z;
      const d = Math.hypot(dx, dz) || 0.0001;
      if (d < minD) { p.x = o.x + (dx / d) * minD; p.z = o.z + (dz / d) * minD; }
    };
    for (const pl of pillars) if (p.y < pl.top - 0.25) pushOut(pl, pl.r + PLAYER_RADIUS);
    for (const t of trees) pushOut(t, t.r + PLAYER_RADIUS);

    // pulo com "coyote time" e buffer para ficar gostoso de controlar
    player.coyote = player.onGround ? 0.12 : player.coyote - dt;
    player.jumpBuffer -= dt;
    if (player.jumpBuffer > 0 && (player.coyote > 0 || player.swimming)) {
      player.vel.y = player.swimming ? SWIM_JUMP : JUMP_SPEED;
      player.coyote = 0;
      player.jumpBuffer = 0;
      player.onGround = false;
      player.swimming = false;
      sfx.jump();
    }

    // voo: segurando Espaço no ar, enquanto as asas tiverem energia
    if (!player.onGround && !player.swimming && (keys.Space || pad.jump) && player.energy > 0) {
      player.flying = true;
      player.energy = Math.max(0, player.energy - dt);
      const lift = p.y - terrainHeight(p.x, p.z) > FLY_CEILING ? 0 : FLY_LIFT;
      player.vel.y += (lift - player.vel.y) * (1 - Math.exp(-6 * dt));
      player.flapTimer -= dt;
      if (player.flapTimer <= 0) {
        sfx.flap();
        rumble(0, 160, 0.12);
        player.flapTimer = 0.2;
      }
      if (player.energy === 0 && !player.tiredWarned) {
        showToast('Asas cansadas! Pouse para recarregar 🪽');
        player.tiredWarned = true;
      }
    } else {
      player.flying = false;
      if (player.onGround) {
        player.energy = Math.min(FLY_TIME, player.energy + ENERGY_RECHARGE * dt);
        player.tiredWarned = false;
      }
    }

    const prevY = p.y;
    const swimY = waterLevelAt(p.x, p.z) - SWIM_DEPTH;
    if (player.swimming) {
      // boia: uma mola puxa o corpo para a linha d'água, com amortecimento
      player.vel.y += ((swimY - p.y) * 12 - player.vel.y * 5) * dt;
    } else if (!player.flying) {
      player.vel.y -= GRAVITY * dt;
    }
    p.y += player.vel.y * dt;

    let floor = terrainHeight(p.x, p.z);
    for (const pl of pillars) {
      if (Math.hypot(p.x - pl.x, p.z - pl.z) < pl.r + 0.3 && prevY >= pl.top - 0.25) floor = Math.max(floor, pl.top);
    }
    const wasOnGround = player.onGround;
    const wasSwimming = player.swimming;
    // nada quando a água é funda o bastante e o corpo chegou na linha d'água
    if (floor < swimY && p.y <= swimY + 0.3) {
      p.y = Math.max(p.y, floor);
      player.swimming = true;
      player.onGround = false;
    } else if (p.y <= floor || (wasOnGround && player.vel.y <= 0 && p.y - floor < 0.35)) {
      p.y = floor;
      player.vel.y = 0;
      player.onGround = true;
      player.swimming = false;
    } else {
      player.onGround = false;
      player.swimming = false;
    }

    if (player.swimming && !wasSwimming) {
      splash({ x: p.x, y: swimY + SWIM_DEPTH, z: p.z }, Math.min(Math.abs(player.vel.y) / 15, 1));
      player.vel.y *= 0.3;
      if (!player.swamOnce) {
        player.swamOnce = true;
        showToast('Splash! Na água ele nada mais devagar 🌊');
      }
    }

    // coleta
    for (const pastel of pastels) {
      if (pastel.collected) continue;
      const gp = pastel.group.position;
      const d = Math.hypot(p.x - pastel.x, p.y + 1.3 - gp.y, p.z - pastel.z);
      if (d < COLLECT_RADIUS) {
        pastel.collected = true;
        setMeshVisible(pastel.group, false);
        burst({ x: gp.x, y: gp.y, z: gp.z });
        sfx.collect();
        rumble(1, 110, 0.8);
        score++;
        $('count').textContent = score;
        showToast(`Pastel ${pastel.flavor}! 🥟`);
        if (score === pastels.length) winGame();
      }
    }
  }

  // ---------- câmera e bússola ----------
  function updateCamera(dt) {
    const p = player.pos;
    const t = 1 - Math.exp(-10 * dt);
    cam.target.x = lerp(cam.target.x, p.x, t);
    cam.target.y = lerp(cam.target.y, p.y + 1.8, t);
    cam.target.z = lerp(cam.target.z, p.z, t);
    const cp = Math.cos(cam.pitch);
    const cx = cam.target.x + Math.sin(cam.yaw) * cp * cam.dist;
    const cz = cam.target.z + Math.cos(cam.yaw) * cp * cam.dist;
    const cy = Math.max(cam.target.y + Math.sin(cam.pitch) * cam.dist, terrainHeight(cx, cz) + 0.6, waterLevelAt(cx, cz) + 0.6);
    camera.position.set(cx, cy, cz);
    camera.target.set(cam.target.x, cam.target.y, cam.target.z);
    sky.position.set(cx, cy, cz);
    sun.position.set(p.x + 30, p.y + 50, p.z + 20);
  }

  function updateCompass() {
    let nearest = null, best = Infinity;
    for (const pastel of pastels) {
      if (pastel.collected) continue;
      const d = Math.hypot(pastel.x - player.pos.x, pastel.z - player.pos.z);
      if (d < best) { best = d; nearest = pastel; }
    }
    if (!nearest) return;
    const dx = nearest.x - player.pos.x, dz = nearest.z - player.pos.z;
    const fx = -Math.sin(cam.yaw), fz = -Math.cos(cam.yaw);
    const forward = dx * fx + dz * fz;
    const right = dx * fz - dz * fx;
    $('arrow').style.transform = `rotate(${Math.atan2(right, forward)}rad)`;
    $('dist').textContent = `${Math.round(best)} m`;
  }

  // ---------- loop ----------
  // ?seed=123 na URL repete um mapa específico na primeira partida
  buildWorld(Number(new URLSearchParams(location.search).get('seed')) || randomSeed());
  Object.assign(player.pos, { x: 0, y: terrainHeight(0, 0), z: 0 });
  Object.assign(cam.target, { x: 0, y: player.pos.y + 1.8, z: 0 });
  updateClouds(0);

  onBeforeRender(scene, (deltaMs) => {
    const dt = Math.min(deltaMs / 1000, 0.05);
    pollGamepad();
    if (state === 'paused') return;
    elapsedTotal += dt;

    if (state === 'playing') {
      updatePlayer(dt);
      elapsed += dt;
      $('timer').textContent = formatTime(elapsed);
      $('energy-fill').style.width = `${(player.energy / FLY_TIME) * 100}%`;
      updateCompass();
    } else if (state === 'menu') {
      cam.yaw += dt * 0.25;
    }

    unicorn.root.position.set(player.pos.x, player.pos.y, player.pos.z);
    unicorn.root.rotation.y = player.heading;
    const speed = Math.hypot(player.vel.x, player.vel.z);
    unicorn.animate(dt, elapsedTotal, state === 'playing' ? speed : 0, player.onGround, player.vel.y, player.flying, player.swimming,
      player.pos, player.heading, lerp(CLEAR.wind, STORM.wind, weather.intensity));

    if (player.swimming) {
      const t = (elapsedTotal * 0.8) % 1;
      ripple.position.set(player.pos.x, player.pos.y + SWIM_DEPTH + 0.03, player.pos.z);
      ripple.scaling.set(1 + t, 0.15, 1 + t);
      rippleMat.alpha = 0.6 * (1 - t);
      markMaterialUboDirty(rippleMat);
    }
    setMeshVisible(ripple, player.swimming);

    for (const p of pastels) {
      if (p.collected) continue;
      p.spin.rotation.y += dt * 1.6;
      p.group.position.y = p.y + Math.sin(elapsedTotal * 2 + p.phase) * 0.2;
    }
    updateClouds(dt);
    updateWeather(dt);
    updateSparks(dt);
    updateButterflies(dt);
    updateCamera(dt);
    const pp = player.pos;
    setShaderUniform(grassMat, 'center', [0, 0, 0, elapsedTotal]);
    setShaderUniform(grassMat, 'player', [pp.x, pp.y, pp.z, 0]);
    setShaderUniform(waterMat, 'params', [elapsedTotal, ...(relief.lake ? [relief.lake.r + 6, relief.lake.x, relief.lake.z] : [1, 0, 0])]);
  });

  // cena com MSAA → bloom → tela
  const sceneTarget = createRenderTarget({ lbl: 'scene', format: engine.format, dFormat: 'depth24plus-stencil8', samples: 4, size: engine });
  const resolved = createRenderTarget({ lbl: 'scene-resolved', format: engine.format, samples: 1, size: engine });
  addTask(scene, createRenderTask({ name: 'scene', rt: sceneTarget, rst: resolved, clrColor: scene.clearColor }, engine, scene));
  addTask(scene, createBloomPostProcessTask({
    name: 'bloom', sourceTexture: resolved, targetTexture: engine.scRT,
    threshold: 0.93, weight: 0.2, kernel: 48, bloomScale: 0.5,
  }, engine, scene));

  await registerSceneWithShadowSupport(scene);
  await startEngine(engine);
  $('loading').classList.add('hidden');
}

let state = 'menu';

main().catch((err) => {
  console.error(err);
  $('loading').classList.add('hidden');
  $('nogpu').classList.remove('hidden');
  $('menu').classList.add('hidden');
});
