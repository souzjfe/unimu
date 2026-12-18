import {
  addAnimationGroups,
  addToScene,
  createAnimationManager,
  createMeshFromData,
  createTransformNode,
  enableAnimationBlending,
  evaluateAnimationTrack,
  getAnimationGroupTracks,
  loadGltf,
  playAnimation,
  setAnimationWeight,
  setPbrIridescence,
  updateAnimationManager,
} from '@babylonjs/lite';
import { buildWingGeometry } from './unicorn.js';

// "Just a Unicorn!" por nottodayrender (CC BY 4.0):
// https://sketchfab.com/3d-models/just-a-unicorn-8d0ae2d4b1ac4d1f8ab2adcdcc01cc8f
const MODEL_URL = `${import.meta.env.BASE_URL}models/just_a_unicorn.glb`;
const SCALE = 0.36; // o arquivo tem ~8 unidades de altura; fica com ~2,9 m com o chifre
// Velocidade com que o casco apoiado anda para trás em cada animação (unidades do arquivo/s),
// medida nas chaves dos controles dos pés. Tocando a animação em velocidade × (jogo ÷ natural),
// o casco acompanha o chão em vez de escorregar.
const NATURAL_SPEED = { walk: 1.92 * SCALE, run: 4.35 * SCALE };

const clamp = (v, a, b) => Math.min(Math.max(v, a), b);

// Cada animação do arquivo mexe num conjunto diferente de ossos (a pose parada não mexe na
// crina, por exemplo). Misturando, esses ossos recebem só parte do peso e a crina "encolhe".
// Aqui o GLB é ajustado antes de carregar: ficam só as animações usadas, e cada uma ganha
// uma chave fixa na pose de repouso para os ossos que ela não anima.
async function loadBlendableGlb(url, keep) {
  const buf = await (await fetch(url)).arrayBuffer();
  const view = new DataView(buf);
  const jsonLen = view.getUint32(12, true);
  const gltf = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 20, jsonLen)));
  const binStart = 20 + jsonLen;
  const binLen = view.getUint32(binStart, true);
  const bin = new Uint8Array(buf, binStart + 8, binLen);

  gltf.animations = gltf.animations.filter((a) => keep.some((k) => a.name.includes(k)));
  const targets = new Map();
  for (const a of gltf.animations) for (const c of a.channels) targets.set(`${c.target.node}/${c.target.path}`, c.target);

  const extra = [];
  let extraLen = 0;
  const bufferView = gltf.bufferViews.length;
  const addAccessor = (values, type, minmax) => {
    const accessor = { bufferView, byteOffset: extraLen, componentType: 5126, count: 1, type };
    if (minmax) Object.assign(accessor, { min: values, max: values });
    extra.push(new Float32Array(values));
    extraLen += values.length * 4;
    gltf.accessors.push(accessor);
    return gltf.accessors.length - 1;
  };
  const time = addAccessor([0], 'SCALAR', true);
  const restValue = new Map();
  for (const a of gltf.animations) {
    const has = new Set(a.channels.map((c) => `${c.target.node}/${c.target.path}`));
    for (const [key, target] of targets) {
      if (has.has(key)) continue;
      if (!restValue.has(key)) {
        const node = gltf.nodes[target.node];
        const [value, type] = target.path === 'rotation' ? [node.rotation ?? [0, 0, 0, 1], 'VEC4']
          : target.path === 'scale' ? [node.scale ?? [1, 1, 1], 'VEC3'] : [node.translation ?? [0, 0, 0], 'VEC3'];
        restValue.set(key, addAccessor(value, type));
      }
      a.samplers.push({ input: time, output: restValue.get(key), interpolation: 'STEP' });
      a.channels.push({ sampler: a.samplers.length - 1, target: { ...target } });
    }
  }
  gltf.bufferViews.push({ buffer: 0, byteOffset: binLen, byteLength: extraLen });
  gltf.buffers[0].byteLength = binLen + extraLen;

  // remonta o GLB: JSON (completado com espaços) + binário (completado com zeros)
  const pad4 = (n) => (n + 3) & ~3;
  const jsonBytes = new TextEncoder().encode(JSON.stringify(gltf));
  const jsonPadded = pad4(jsonBytes.length);
  const binPadded = pad4(binLen + extraLen);
  const out = new Uint8Array(12 + 8 + jsonPadded + 8 + binPadded);
  const ov = new DataView(out.buffer);
  ov.setUint32(0, 0x46546c67, true); ov.setUint32(4, 2, true); ov.setUint32(8, out.length, true);
  ov.setUint32(12, jsonPadded, true); ov.setUint32(16, 0x4e4f534a, true);
  out.set(jsonBytes, 20); out.fill(0x20, 20 + jsonBytes.length, 20 + jsonPadded);
  const b = 20 + jsonPadded;
  ov.setUint32(b, binPadded, true); ov.setUint32(b + 4, 0x004e4942, true);
  out.set(bin, b + 8);
  let o = b + 8 + binLen;
  for (const f of extra) { out.set(new Uint8Array(f.buffer), o); o += f.byteLength; }
  return out.buffer;
}
const smoothstep = (x, a, b) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };

// ---------- matrizes 4x4 (coluna-maior, mesmo layout do worldMatrix do Babylon) ----------
function compose([tx, ty, tz], [x, y, z, w], [sx, sy, sz]) {
  return [
    (1 - 2 * (y * y + z * z)) * sx, 2 * (x * y + z * w) * sx, 2 * (x * z - y * w) * sx, 0,
    2 * (x * y - z * w) * sy, (1 - 2 * (x * x + z * z)) * sy, 2 * (y * z + x * w) * sy, 0,
    2 * (x * z + y * w) * sz, 2 * (y * z - x * w) * sz, (1 - 2 * (x * x + y * y)) * sz, 0,
    tx, ty, tz, 1,
  ];
}
function mul(a, b) {
  const o = new Array(16);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) {
    o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3];
  }
  return o;
}
const origin = (m) => [m[12], m[13], m[14]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const norm3 = (v) => { const l = Math.hypot(...v) || 1; return v.map((c) => c / l); };
// quaternion que gira a direção a até a direção b
function quatFromTo(a, b) {
  const c = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const w = 1 + a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const l = Math.hypot(c[0], c[1], c[2], w) || 1;
  return [c[0] / l, c[1] / l, c[2] / l, w / l];
}
function rotateByQuat([x, y, z, w], v) {
  const ux = y * v[2] - z * v[1] + w * v[0], uy = z * v[0] - x * v[2] + w * v[1], uz = x * v[1] - y * v[0] + w * v[2];
  return [v[0] + 2 * (y * uz - z * uy), v[1] + 2 * (z * ux - x * uz), v[2] + 2 * (x * uy - y * ux)];
}

export async function createUnicornModel({ engine, scene, pbr, linear, shadowCasters, WALK_SPEED, RUN_SPEED }) {
  const asset = await loadGltf(engine, await loadBlendableGlb(MODEL_URL, ['PoseLib', 'Walking', 'RUNFIN']));
  // as animações ficam num gerenciador nosso, para misturar andar/correr pela velocidade
  const groups = asset.animationGroups ?? [];
  asset.animationGroups = [];

  const link = (child, parent) => { child.parent = parent; parent.children.push(child); };
  const root = createTransformNode('unicorn');
  const model = createTransformNode('model');
  const holder = createTransformNode('gltf');
  link(model, root);
  link(holder, model);
  holder.scaling.set(SCALE, SCALE, SCALE);
  for (const e of asset.entities) link(e, holder);

  const meshes = [];
  const collect = (n) => { if (n.material) meshes.push(n); for (const c of n.children ?? []) collect(c); };
  asset.entities.forEach(collect);
  // o material do corpo vem com a textura multiplicada por 70%; deixa a cor como na textura
  // e um pouco mais de luz do céu, para não ficar acinzentado com o tone mapping
  for (const m of meshes) {
    const mat = m.material;
    if (mat.baseColorFactor) mat.baseColorFactor = [1, 1, 1, mat.baseColorFactor[3] ?? 1];
    mat.environmentIntensity = 1.25;
  }

  // asas de penas presas nas costas (o modelo original não tem asas)
  const [wingGeoR, wingGeoL] = buildWingGeometry(linear);
  const wingMat = pbr('#ffffff', { rough: 0.6, doubleSided: true, env: 1.3 });
  setPbrIridescence(wingMat, { isEnabled: true, intensity: 0.35, indexOfRefraction: 1.3, minimumThickness: 250, maximumThickness: 550 });
  const wings = [];
  // as asas ficam num suporte que acompanha a coluna do esqueleto (ver followSpine)
  const wingRig = createTransformNode('wingRig');
  link(wingRig, model);
  for (const s of [1, -1]) {
    const wing = createTransformNode('wing');
    wing.position.set(s * 0.3, 1.12, -0.05); // meio das costas, dos lados do dorso
    wing.scaling.set(0.74, 0.74, 0.74);
    link(wing, wingRig);
    const geo = s > 0 ? wingGeoR : wingGeoL;
    const mesh = createMeshFromData(engine, 'wing', geo.positions, geo.normals, geo.indices, undefined, undefined, undefined, geo.colors);
    mesh.material = wingMat;
    link(mesh, wing);
    meshes.push(mesh);
    wings.push({ wing, side: s });
  }

  for (const m of meshes) { m.receiveShadows = true; shadowCasters.push(m); }
  addToScene(scene, root);

  // ---------- animações ----------
  const manager = createAnimationManager({ engine });
  addAnimationGroups(manager, groups);
  const find = (key) => groups.find((g) => g.name.includes(key));
  const clips = { idle: find('PoseLib'), walk: find('Walking'), run: find('RUNFIN') };
  const weights = { idle: 1, walk: 0, run: 0 };
  for (const g of groups) setAnimationWeight(g, 0);
  for (const [key, g] of Object.entries(clips)) {
    if (!g) continue;
    g.loopAnimation = g.duration > 0;
    setAnimationWeight(g, weights[key]);
    playAnimation(g);
  }
  enableAnimationBlending(manager);

  // ---------- coluna: onde está o dorso a cada quadro ----------
  // O Babylon Lite anima o esqueleto direto na placa de vídeo (os nós dos ossos não se mexem),
  // então a pose do dorso é calculada aqui: as curvas dos ossos da coluna são avaliadas com os
  // mesmos pesos da mistura e compostas da raiz do esqueleto até o osso.
  const nodes = new Map();
  const index = (n) => { if (n.name) nodes.set(n.name, n); for (const c of n.children ?? []) index(c); };
  asset.entities.forEach(index);
  const byPrefix = (prefix) => [...nodes.values()].find((n) => n.name.startsWith(prefix));
  const rootJoint = byPrefix('_rootJoint');
  const chainTo = (bone) => { const chain = []; for (let n = bone; n && n !== rootJoint.parent; n = n.parent) chain.unshift(n); return chain; };
  const spine = { front: chainTo(byPrefix('Body.003')), back: chainTo(byPrefix('Body.001')) };
  // do espaço do esqueleto para o espaço do modelo (fixo: ninguém acima da raiz é animado)
  const toModel = Array.from(rootJoint.parent.worldMatrix);
  const trackIndex = new Map(Object.values(clips).filter(Boolean).map((g) => [g, new Map(
    getAnimationGroupTracks(g).map((t, i) => [`${t.target.targetName}/${t.target.path}`, i]),
  )]));
  const rest = (n, path) => path === 'translation' ? [n.position.x, n.position.y, n.position.z]
    : path === 'rotation' ? [n.rotationQuaternion.x, n.rotationQuaternion.y, n.rotationQuaternion.z, n.rotationQuaternion.w]
      : [n.scaling.x, n.scaling.y, n.scaling.z];
  // valor de um canal misturando as animações pelos pesos (quaternions no mesmo hemisfério)
  const sample = (n, path, w) => {
    let acc = null, total = 0;
    for (const [key, g] of Object.entries(clips)) {
      const weight = w[key];
      const idx = g && weight > 1e-3 ? trackIndex.get(g).get(`${n.name}/${path}`) : undefined;
      if (idx === undefined) continue;
      const v = evaluateAnimationTrack(g, idx, g.duration > 0 ? g.currentTime % g.duration : 0);
      if (!acc) acc = v.map(() => 0);
      const sign = path === 'rotation' && acc.some((x) => x !== 0) && v.reduce((d, x, i) => d + x * acc[i], 0) < 0 ? -1 : 1;
      v.forEach((x, i) => { acc[i] += x * weight * sign; });
      total += weight;
    }
    if (!acc) return rest(n, path);
    if (path === 'rotation') { const l = Math.hypot(...acc) || 1; return acc.map((x) => x / l); }
    return acc.map((x) => x / total);
  };
  const bonePos = (chain, w) => {
    let m = toModel;
    for (const n of chain) m = mul(m, compose(sample(n, 'translation', w), sample(n, 'rotation', w), sample(n, 'scale', w)));
    return origin(m);
  };
  // referência: a pose parada (as asas foram posicionadas nela)
  const IDLE = { idle: 1, walk: 0, run: 0 };
  const refFront = bonePos(spine.front, IDLE), refBack = bonePos(spine.back, IDLE);
  const refMid = refFront.map((v, i) => (v + refBack[i]) / 2);
  const refDir = norm3(sub(refFront, refBack));
  function followSpine() {
    const f = bonePos(spine.front, weights), b = bonePos(spine.back, weights);
    const mid = f.map((v, i) => (v + b[i]) / 2);
    const q = quatFromTo(refDir, norm3(sub(f, b)));
    const r = rotateByQuat(q, refMid);
    wingRig.position.set(mid[0] - r[0], mid[1] - r[1], mid[2] - r[2]);
    wingRig.rotationQuaternion.set(q[0], q[1], q[2], q[3]);
  }

  let wingPhase = 0;
  let wingAmp = 0.08;
  let wingBase = 0.5;
  let modelY = 0, modelPitch = 0;
  return {
    root,
    animate(dt, time, speed, onGround, vy, flying, swimming) {
      const k = 1 - Math.exp(-8 * dt);
      // quanto de cada animação: parado → andando → correndo; no ar, o galope mais lento
      let target;
      if (onGround || swimming) {
        // passo só bem devagar (analógico pouco inclinado); acima disso, galope
        const moving = smoothstep(speed, 0.15, 0.8);
        const running = swimming ? 0 : smoothstep(speed, 1.4, 2.4);
        target = { idle: 1 - moving, walk: moving * (1 - running), run: moving * running };
        if (clips.walk) clips.walk.speedRatio = clamp(speed / NATURAL_SPEED.walk, 0.4, 4);
        if (clips.run) clips.run.speedRatio = clamp(speed / NATURAL_SPEED.run, 0.6, 6);
        modelY = swimming ? Math.sin(time * 2.5) * 0.06 : 0;
        modelPitch += (0 - modelPitch) * k;
      } else {
        target = { idle: 0, walk: 0, run: 1 };
        if (clips.run) clips.run.speedRatio = flying ? 0.9 : 1.2;
        modelY *= 1 - k;
        modelPitch += (clamp(-vy * 0.03, -0.3, 0.3) - modelPitch) * k;
      }
      for (const key of Object.keys(weights)) {
        weights[key] += (target[key] - weights[key]) * k;
        if (clips[key]) setAnimationWeight(clips[key], weights[key]);
      }
      updateAnimationManager(manager, dt * 1000);
      followSpine();
      model.position.y = modelY;
      model.rotation.x = modelPitch;

      // voando: batida forte; planando: asas abertas; no chão: só um leve abano (o resto é o corpo)
      const pace = clamp(speed / RUN_SPEED, 0, 1);
      const [freq, amp, base] = flying ? [16, 0.75, 0.35] : swimming ? [3, 0.05, 0.7]
        : onGround ? [2 + pace * 4, 0.08 + pace * 0.08, 0.5] : [5, 0.12, 0.2];
      wingPhase += dt * freq;
      const kw = 1 - Math.exp(-14 * dt);
      wingAmp += (amp - wingAmp) * kw;
      wingBase += (base - wingBase) * kw;
      const angle = wingBase + Math.sin(wingPhase) * wingAmp;
      for (const { wing, side } of wings) wing.rotation.set(0.3, side * 0.3, side * angle);
    },
  };
}
