import {
  addToScene,
  createCylinder,
  createMeshFromData,
  createSphere,
  createSphereData,
  createTransformNode,
  setPbrClearCoat,
  setPbrIridescence,
  setPbrSheen,
  updateMeshNormals,
  updateMeshPositions,
} from '@babylonjs/lite';
import { cutBelow, ellipsoid, meshSculpt, mirrorX, roundCone, sculpt } from './sdf.js';

// Unicórnio esculpido por campos de distância, com anatomia de cavalo (cabeça longa, pescoço
// arqueado, pernas com joelho/jarrete) e crina e cauda de mechas com física (Verlet).
// Coordenadas do modelo: chão em y = 0, focinho apontando para +z.

const TAU = Math.PI * 2;
const clamp = (v, a, b) => Math.min(Math.max(v, a), b);
const lerp = (a, b, t) => a + (b - a) * t;
const mixc = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
const norm = ([x, y, z]) => { const l = Math.hypot(x, y, z) || 1; return [x / l, y / l, z / l]; };
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];

// estrela de 5 pontas no plano (u, v): distância com sinal (Inigo Quilez)
function star2d(u, v, r, rf) {
  const k1x = 0.809016994, k1y = -0.587785252;
  const k2x = -k1x, k2y = k1y;
  let px = Math.abs(u), py = v;
  let d = 2 * Math.max(k1x * px + k1y * py, 0);
  px -= d * k1x; py -= d * k1y;
  d = 2 * Math.max(k2x * px + k2y * py, 0);
  px -= d * k2x; py -= d * k2y;
  px = Math.abs(px);
  py -= r;
  const bax = rf * -k1y, bay = rf * k1x - 1; // rf * (-k1.y, k1.x) - (0, 1)
  const h = clamp((px * bax + py * bay) / (bax * bax + bay * bay), 0, r);
  return Math.hypot(px - bax * h, py - bay * h) * Math.sign(py * bax - px * bay);
}

// asas de penas (direita e esquerda): um "braço", uma camada de cobertura e penas em leque
export function buildWingGeometry(linear) {
  const WING_THIN = 2.2;
  const wingParts = [
    { d: roundCone([0, 0, 0], [0.55, 0, -0.04], 0.07, 0.05), color: linear('#ffffff') },
    { d: roundCone([0.55, 0, -0.04], [1.05, 0, -0.2], 0.05, 0.03), color: linear('#ffffff'), k: 0.05 },
    { d: ellipsoid([0.5, 0, -0.22], [0.56, 0.05, 0.26]), color: linear('#fffafd'), k: 0.08 },
  ];
  for (let i = 0; i < 9; i++) {
    const t = i / 8;
    const base = [lerp(0.05, 1.0, t), 0, lerp(-0.05, -0.2, t)];
    const ang = lerp(-1.55, -0.45, t), L = lerp(0.5, 0.66, Math.sin(t * Math.PI * 0.8));
    const tip = [base[0] + Math.cos(ang) * L * 0.7 + t * 0.1, 0, base[2] + Math.sin(ang) * L];
    wingParts.push({ d: roundCone(base, tip, 0.1, 0.075), color: mixc(linear('#fff6fb'), linear('#e5c4ff'), t * 0.7 + 0.3), k: 0.07, soft: 0.05 });
  }
  const wingShape = sculpt(wingParts);
  const right = meshSculpt({
    field: (x, y, z) => wingShape.field(x, y * WING_THIN, z) / WING_THIN,
    colorAt: wingShape.colorAt,
  }, [-0.15, -0.06, -0.95], [1.3, 0.06, 0.15], 0.014);
  return [right, mirrorX(right)];
}

export function createUnicorn({ engine, scene, pbr, linear, shadowCasters, terrainHeight, WALK_SPEED, SWIM_SLOWDOWN }) {
  const root = createTransformNode('unicorn');
  const model = createTransformNode('model');
  const link = (child, parent) => { child.parent = parent; parent.children.push(child); };
  link(model, root);
  const meshes = [];

  // ---------- cores e materiais ----------
  const coatTop = linear('#fff9fd');
  const coatLow = linear('#f1e4ff');
  const muzzle = linear('#f1e8fd');
  const nostril = linear('#b9a3dc');
  const innerEar = linear('#f4c6e6');
  const hoofCol = linear('#cbb6f6');
  const feather = linear('#f1e8ff');
  const starCol = linear('#ffffff');
  // pelagem: mais clara em cima, puxando para o lilás nas pernas
  const coat = (y) => mixc(coatLow, coatTop, clamp((y - 0.55) / 1.0, 0, 1));

  const coatMat = pbr('#ffffff', { rough: 0.6, env: 1.35 });
  setPbrSheen(coatMat, { isEnabled: true, color: [1, 0.94, 1], roughness: 0.45, intensity: 0.3 });
  const hornMat = pbr('#ffffff', { rough: 0.22, metal: 0.15, emissive: [0.05, 0.04, 0.06] });
  setPbrIridescence(hornMat, { isEnabled: true, intensity: 1, indexOfRefraction: 1.35, minimumThickness: 250, maximumThickness: 650 });
  setPbrClearCoat(hornMat, { isEnabled: true, intensity: 0.6, roughness: 0.15 });
  const eyeMat = pbr('#ffffff', { rough: 0.2 });
  setPbrClearCoat(eyeMat, { isEnabled: true, intensity: 1, roughness: 0.03 });
  const sparkleMat = pbr('#ffffff', { emissive: [0.85, 0.85, 0.9] });
  const lashMat = pbr('#2a1d3c', { rough: 0.6 });
  const hairMat = pbr('#ffffff', { rough: 0.42, env: 1.25 });
  setPbrSheen(hairMat, { isEnabled: true, color: [1, 1, 1], roughness: 0.35, intensity: 0.6 });
  const wingMat = pbr('#ffffff', { rough: 0.6, doubleSided: true, env: 1.3 });
  setPbrIridescence(wingMat, { isEnabled: true, intensity: 0.35, indexOfRefraction: 1.3, minimumThickness: 250, maximumThickness: 550 });

  const addPart = (parent, geo, material, name) => {
    const mesh = createMeshFromData(engine, name, geo.positions, geo.normals, geo.indices, undefined, undefined, undefined, geo.colors);
    mesh.material = material;
    link(mesh, parent);
    meshes.push(mesh);
    return mesh;
  };
  const pivot = (parent, x, y, z) => {
    const g = createTransformNode('pivot');
    g.position.set(x, y, z);
    link(g, parent);
    return g;
  };
  // peças sem cor própria usam a pelagem; offsetY leva o y local da peça para a altura no modelo
  const shapeWithCoat = (parts, offsetY = 0) => {
    const coatAt = (x, y) => coat(y + offsetY);
    return sculpt(parts.map((p) => ({ ...p, color: p.color ?? coatAt })));
  };

  // ---------- tronco ----------
  const torso = [
    { d: ellipsoid([0, 1.33, -0.02], [0.37, 0.4, 0.68]) },
    { d: ellipsoid([0, 1.38, 0.46], [0.34, 0.42, 0.33]), k: 0.18 },
    { d: ellipsoid([0, 1.42, -0.52], [0.37, 0.42, 0.38]), k: 0.18 },
    { d: ellipsoid([0, 1.17, 0.0], [0.32, 0.25, 0.5]), k: 0.2 },
    { d: ellipsoid([0, 1.62, -0.5], [0.27, 0.14, 0.3]), k: 0.12 },
    { d: ellipsoid([0, 1.66, 0.3], [0.15, 0.14, 0.26]), k: 0.12 },
    { d: roundCone([0, 1.6, -0.84], [0, 1.47, -1.02], 0.09, 0.06), k: 0.1 },
  ];
  for (const s of [1, -1]) {
    torso.push(
      { d: ellipsoid([s * 0.15, 1.45, 0.42], [0.2, 0.3, 0.24]), k: 0.12 }, // ombro
      { d: ellipsoid([s * 0.15, 1.38, -0.55], [0.22, 0.32, 0.28]), k: 0.12 }, // anca
      // estrelinhas brilhantes na garupa
      { d: (x, y, z) => Math.max(star2d(z + 0.48, y - 1.47, 0.12, 0.42), Math.abs(x - s * 0.36) - 0.25), color: starCol, paint: true, soft: 0.012 },
      { d: (x, y, z) => Math.max(star2d(z + 0.25, y - 1.27, 0.07, 0.42), Math.abs(x - s * 0.36) - 0.25), color: starCol, paint: true, soft: 0.012 },
    );
  }
  addPart(model, meshSculpt(shapeWithCoat(torso), [-0.5, 0.8, -1.12], [0.5, 1.84, 0.88], 0.024), coatMat, 'torso');

  // ---------- pescoço e cabeça (giram juntos num pivô dentro do peito) ----------
  const NECK = [0, 1.55, 0.45];
  const neck = pivot(model, ...NECK);
  const local = ([x, y, z]) => [x - NECK[0], y - NECK[1], z - NECK[2]];
  const head = [
    { d: roundCone([0, 1.48, 0.42], [0, 2.08, 0.84], 0.3, 0.19) },
    { d: ellipsoid([0, 1.95, 0.6], [0.14, 0.28, 0.18]), k: 0.14 }, // arco da crista
    { d: ellipsoid([0, 2.33, 0.98], [0.2, 0.21, 0.22]), k: 0.12 }, // crânio
    { d: ellipsoid([0, 2.19, 1.0], [0.19, 0.17, 0.19]), k: 0.12 }, // bochecha
    { d: roundCone([0, 2.31, 1.05], [0, 2.15, 1.42], 0.16, 0.12), k: 0.1 }, // chanfro
    { d: ellipsoid([0, 2.1, 1.45], [0.135, 0.125, 0.14]), color: muzzle, k: 0.08, soft: 0.05 }, // focinho
    { d: ellipsoid([0, 2.02, 1.39], [0.085, 0.055, 0.1]), color: muzzle, k: 0.05, soft: 0.04 }, // queixo
  ];
  const EYE = 0.088;
  const eyes = [];
  for (const s of [1, -1]) {
    const center = [s * 0.145, 2.34, 1.12];
    const dir = norm([s * 1, 0.05, 0.5]);
    eyes.push({ s, center, dir });
    head.push(
      { d: ellipsoid([s * 0.15, 2.39, 1.12], [0.075, 0.04, 0.09]), k: 0.05 }, // pálpebra
      { d: roundCone([s * 0.085, 2.47, 0.92], [s * 0.12, 2.77, 0.9], 0.062, 0.012), k: 0.05 }, // orelha
      { d: ellipsoid([s * 0.104, 2.62, 0.955], [0.03, 0.1, 0.018]), color: innerEar, paint: true, soft: 0.012 },
      { d: ellipsoid([s * 0.07, 2.12, 1.58], [0.03, 0.022, 0.02]), color: nostril, paint: true, soft: 0.012 },
    );
  }
  const headShape = shapeWithCoat(head);
  addPart(neck, meshSculpt({
    field: (x, y, z) => headShape.field(x + NECK[0], y + NECK[1], z + NECK[2]),
    colorAt: (x, y, z, out) => headShape.colorAt(x + NECK[0], y + NECK[1], z + NECK[2], out),
  }, local([-0.4, 1.3, 0.22]), local([0.4, 2.85, 1.66]), 0.02), coatMat, 'head');

  // olhos: íris lilás, pupila escura e dois pontinhos de luz; cílios na pálpebra de cima
  const quatFromUp = (d) => {
    const c = cross([0, 1, 0], d), w = 1 + d[1];
    const l = Math.hypot(c[0], c[1], c[2], w) || 1;
    return [c[0] / l, c[1] / l, c[2] / l, w / l];
  };
  for (const { s, center, dir } of eyes) {
    const sd = createSphereData({ segments: 24, diameter: EYE * 2 });
    const n = sd.positions.length / 3;
    const colors = new Float32Array(n * 4);
    const pos = sd.positions.slice();
    for (let i = 0; i < n; i++) {
      const nv = norm([sd.normals[i * 3], sd.normals[i * 3 + 1], sd.normals[i * 3 + 2]]);
      const a = dot(nv, dir);
      const c = a > 0.93 ? linear('#140b1f')
        : a > 0.66 ? mixc(linear('#c7a8ff'), linear('#5b2f9c'), (a - 0.66) / 0.27)
          : linear('#1d1228');
      colors.set([...c, 1], i * 4);
      const p = local(center);
      pos[i * 3] += p[0]; pos[i * 3 + 1] += p[1]; pos[i * 3 + 2] += p[2];
    }
    addPart(neck, { positions: pos, normals: sd.normals, indices: sd.indices, colors }, eyeMat, 'eye');
    for (const [off, r] of [[[0, 0.5, 0.3], 0.024], [[0, -0.35, 0.15], 0.012]]) {
      const p = local(center.map((v, i) => v + norm(dir.map((d, j) => d + off[j]))[i] * EYE * 0.98));
      const spark = createSphere(engine, { segments: 8, diameter: r });
      spark.material = sparkleMat;
      spark.position.set(...p);
      link(spark, neck);
    }
    for (let k = 0; k < 4; k++) {
      // cílios saindo da borda de cima, mais compridos para trás
      const back = k / 3;
      const base = center.map((v, i) => v + norm([dir[0] * 0.55, 0.75, dir[2] * 0.55 - back * 0.55])[i] * EYE * 1.02);
      const out = norm([s * (0.45 + back * 0.3), 0.75, 0.25 - back * 0.6]);
      const lash = createCylinder(engine, { height: 0.07 + back * 0.02, diameterTop: 0.002, diameterBottom: 0.012, tessellation: 5 });
      lash.material = lashMat;
      const q = quatFromUp(out);
      lash.rotationQuaternion.set(...q);
      const tip = local(base.map((v, i) => v + out[i] * (0.035 + back * 0.01)));
      lash.position.set(...tip);
      link(lash, neck);
    }
  }

  // chifre perolado: espiral de dois sulcos, com reflexos de arco-íris
  const HORN_L = 0.62;
  const hornShape = {
    field: (x, y, z) => {
      const t = clamp(y / HORN_L, 0, 1);
      const groove = Math.sin(2 * Math.atan2(x, z) - y * 30) * 0.012 * (1 - t);
      return roundCone([0, 0, 0], [0, HORN_L, 0], 0.07, 0.005)(x, y, z) + groove;
    },
    colorAt: (x, y, z, out) => {
      const band = 0.5 + 0.5 * Math.sin(2 * Math.atan2(x, z) - y * 30);
      const c = mixc(linear('#fffaf0'), linear('#f2dcff'), band * 0.6 + clamp(y / HORN_L, 0, 1) * 0.2);
      out[0] = c[0]; out[1] = c[1]; out[2] = c[2];
    },
  };
  const horn = addPart(neck, meshSculpt(hornShape, [-0.09, -0.1, -0.09], [0.09, HORN_L + 0.03, 0.09], 0.0065), hornMat, 'horn');
  horn.position.set(...local([0, 2.49, 1.03]));
  horn.rotation.x = 0.52;

  // ---------- pernas: parte de cima no quadril, de baixo no joelho/jarrete ----------
  const lowerLeg = meshSculpt(shapeWithCoat([
    { d: roundCone([0, 0, 0], [0, -0.38, 0], 0.075, 0.06) },
    { d: ellipsoid([0, -0.42, -0.01], [0.075, 0.07, 0.08]), k: 0.05 },
    { d: roundCone([0, -0.42, 0], [0, -0.52, 0.03], 0.065, 0.06), k: 0.04 },
    { d: ellipsoid([0, -0.47, -0.025], [0.1, 0.085, 0.1]), color: feather, k: 0.06, soft: 0.04 }, // tufo
    { d: cutBelow(roundCone([0, -0.5, 0.035], [0, -0.585, 0.05], 0.075, 0.095), -0.6), color: hoofCol, k: 0.02, soft: 0.008 },
  ], 0.6), [-0.15, -0.65, -0.16], [0.15, 0.1, 0.18], 0.016);
  const frontUpper = meshSculpt(shapeWithCoat([
    { d: roundCone([0, 0.28, 0], [0, -0.42, 0.0], 0.16, 0.09) },
    { d: ellipsoid([0, 0.06, -0.09], [0.12, 0.15, 0.12]), k: 0.08 },
    { d: ellipsoid([0, -0.45, 0.01], [0.085, 0.08, 0.08]), k: 0.05 },
  ], 1.05), [-0.22, -0.56, -0.26], [0.22, 0.5, 0.22], 0.018);
  const hindUpper = meshSculpt(shapeWithCoat([
    { d: roundCone([0, 0.22, 0.04], [0, -0.55, -0.08], 0.2, 0.085) },
    { d: ellipsoid([0, -0.08, 0.0], [0.15, 0.22, 0.17]), k: 0.1 },
    { d: ellipsoid([0, -0.56, -0.1], [0.08, 0.08, 0.085]), k: 0.05 },
  ], 1.15), [-0.26, -0.68, -0.3], [0.26, 0.48, 0.28], 0.018);
  const legs = [];
  for (const [x, y, z, front] of [[0.19, 1.05, 0.48, 1], [-0.19, 1.05, 0.48, 1], [0.19, 1.15, -0.55, 0], [-0.19, 1.15, -0.55, 0]]) {
    const hip = pivot(model, x, y, z);
    addPart(hip, front ? frontUpper : hindUpper, coatMat, 'legUpper');
    const knee = pivot(hip, 0, front ? -0.45 : -0.55, front ? 0 : -0.08);
    addPart(knee, lowerLeg, coatMat, 'legLower');
    legs.push({ hip, knee, front });
  }

  // ---------- asas ----------
  const [wingGeoR, wingGeoL] = buildWingGeometry(linear);
  const wings = [];
  for (const s of [1, -1]) {
    const wing = pivot(model, s * 0.26, 1.7, 0.28);
    addPart(wing, s > 0 ? wingGeoR : wingGeoL, wingMat, 'wing');
    wings.push({ wing, side: s });
  }

  // ---------- crina e cauda: mechas com física ----------
  const SEG_N = 12; // pontos por mecha
  const RAINBOW = ['#ff6fb0', '#ff9a6b', '#ffd45c', '#7fe0a0', '#69bfff', '#a983ff', '#ff86d6'].map(linear);
  const strands = [];
  // rest: pontos da pose de descanso (coordenadas do modelo); onNeck: segue o pescoço
  const addStrand = (rootPos, startDir, fallDir, length, width, color, onNeck, stiff = 0.12, curl = 0) => {
    const seg = length / (SEG_N - 1);
    const rest = [rootPos];
    let p = rootPos;
    const wavePhase = Math.random() * TAU;
    const waveAxis = norm(cross(norm(fallDir), [0, 0, 1]).map((v, k) => v + (k === 0 ? 0.001 : 0)));
    for (let i = 1; i < SEG_N; i++) {
      const d = norm(mixc(startDir, fallDir, Math.min(i / 3, 1)));
      // ondinhas que crescem em direção à ponta
      const wave = Math.sin(i * 0.9 + wavePhase) * curl * (i / SEG_N);
      p = p.map((v, k) => v + d[k] * seg + waveAxis[k] * wave * seg);
      rest.push(p);
    }
    strands.push({ rest, seg, width, color, onNeck, stiff, pts: rest.map((v) => [...v]), prev: rest.map((v) => [...v]), out: norm([startDir[0], 0.0001, startDir[2]]) });
  };
  // crina: raízes ao longo da crista, caindo quase toda para um lado (como um penteado)
  const crest = [[0, 2.5, 0.86], [0, 2.38, 0.74], [0, 2.2, 0.62], [0, 2.01, 0.52], [0, 1.85, 0.42], [0, 1.72, 0.32]];
  const crestAt = (t) => {
    const f = t * (crest.length - 1), i = Math.min(Math.floor(f), crest.length - 2), u = f - i;
    return mixc(crest[i], crest[i + 1], u);
  };
  const MANE_ROOTS = 16;
  for (let r = 0; r < MANE_ROOTS; r++) {
    const t = r / (MANE_ROOTS - 1);
    const base = crestAt(t);
    const color = mixc(RAINBOW[Math.floor(t * 5.99)], RAINBOW[Math.min(Math.floor(t * 5.99) + 1, 6)], (t * 5.99) % 1);
    for (let k = 0; k < 4; k++) {
      const side = k === 3 ? -1 : 1;
      const len = lerp(0.65, 1.0, Math.sin(t * Math.PI * 0.85)) * (0.85 + Math.random() * 0.3);
      addStrand([base[0] + (k - 1.5) * 0.022, base[1] + 0.02, base[2] - 0.02 + (Math.random() - 0.5) * 0.03],
        [side * (0.7 + k * 0.12), 0.45, -0.15], [side * (0.35 + k * 0.08), -1, -0.12 - t * 0.1 - Math.random() * 0.15], len, 0.085 + Math.random() * 0.03,
        mixc(color, RAINBOW[(r + k) % 7], 0.2), true, 0.12, 0.9);
    }
  }
  // topete caindo na testa, entre as orelhas
  for (let k = 0; k < 6; k++) {
    addStrand([(k - 2.5) * 0.022, 2.56, 0.93], [(k - 2.5) * 0.15, 0.4, 1], [(k - 2.5) * 0.25, -1, 0.75], 0.32 + Math.random() * 0.08, 0.07, RAINBOW[k % 3], true, 0.18);
  }
  // cauda longa, quase até o chão
  for (let k = 0; k < 34; k++) {
    const a = (k / 34) * TAU * 3, r = 0.06 * Math.sqrt(((k * 7) % 34) / 33);
    const spread = Math.cos(a) * (0.35 + r * 4);
    const back = 0.15 + ((k * 5) % 34) / 34 * 0.5;
    addStrand([Math.cos(a) * r, 1.47 + Math.sin(a) * r, -1.02], [spread, 0.35, -1], [spread * 0.5, -1, -back],
      1.0 + Math.random() * 0.3, 0.1 + Math.random() * 0.03, RAINBOW[k % 7], false, 0.1, 0.6);
  }

  // malha das mechas: tubinho achatado (losango) em volta de cada ponto
  const RING = 6;
  const hairVerts = strands.length * SEG_N * RING;
  const hairPos = new Float32Array(hairVerts * 3);
  const hairNor = new Float32Array(hairVerts * 3);
  const hairCol = new Float32Array(hairVerts * 4);
  const hairIdx = [];
  strands.forEach((s, si) => {
    const base = si * SEG_N * RING;
    for (let i = 0; i < SEG_N; i++) {
      const tip = i / (SEG_N - 1);
      const c = mixc(s.color, [1, 1, 1], tip * 0.3);
      for (let k = 0; k < RING; k++) hairCol.set([...c, 1], (base + i * RING + k) * 4);
      if (i < SEG_N - 1) {
        for (let k = 0; k < RING; k++) {
          const a = base + i * RING + k, b = base + i * RING + ((k + 1) % RING);
          hairIdx.push(a, b, b + RING, a, b + RING, a + RING);
        }
      }
    }
  });

  // ---------- transformações (modelo → mundo), iguais às dos nós ----------
  const pose = { x: 0, y: 0, z: 0, heading: 0, modelY: 0, pitch: 0, neck: 0 };
  const rotX = (p, a, o) => {
    const c = Math.cos(a), s = Math.sin(a);
    const y = p[1] - o[1], z = p[2] - o[2];
    return [p[0], o[1] + y * c - z * s, o[2] + y * s + z * c];
  };
  const toWorld = (p, onNeck) => {
    let q = onNeck ? rotX(p, pose.neck, NECK) : p;
    q = rotX(q, pose.pitch, [0, 0, 0]);
    q = [q[0], q[1] + pose.modelY, q[2]];
    const c = Math.cos(pose.heading), s = Math.sin(pose.heading);
    return [pose.x + q[0] * c + q[2] * s, pose.y + q[1], pose.z - q[0] * s + q[2] * c];
  };
  const dirToWorld = (d, onNeck) => {
    const a = toWorld([0, 0, 0], onNeck), b = toWorld(d, onNeck);
    return [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
  };
  // esferas de colisão para as mechas não entrarem no corpo
  const colliders = [
    [[0, 1.35, 0], 0.46, false], [[0, 1.4, 0.42], 0.43, false], [[0, 1.42, -0.48], 0.45, false],
    [[0, 1.68, 0.55], 0.29, true], [[0, 1.9, 0.68], 0.24, true], [[0, 2.1, 0.82], 0.2, true],
    [[0, 2.3, 1.0], 0.23, true], [[0, 2.15, 1.32], 0.15, true],
  ];

  function resetHair() {
    for (const s of strands) {
      s.rest.forEach((r, i) => {
        const w = toWorld(r, s.onNeck);
        s.pts[i] = [...w];
        s.prev[i] = [...w];
      });
    }
  }

  let flip = null;
  function buildHairMesh() {
    strands.forEach((s, si) => {
      const base = si * SEG_N * RING;
      const out = dirToWorld(s.out, s.onNeck);
      for (let i = 0; i < SEG_N; i++) {
        const p = s.pts[i];
        const a = s.pts[Math.max(i - 1, 0)], b = s.pts[Math.min(i + 1, SEG_N - 1)];
        const t = norm([b[0] - a[0], b[1] - a[1], b[2] - a[2]]);
        let side = cross(t, out);
        if (Math.hypot(...side) < 1e-4) side = cross(t, [0, 1, 0]);
        side = norm(side);
        const up = norm(cross(side, t));
        const tip = i / (SEG_N - 1);
        // grossa perto da raiz, afinando até a ponta
        const w = s.width * (1 - tip * 0.8) * (i === 0 ? 0.75 : 1);
        const h = w * 0.55;
        for (let k = 0; k < RING; k++) {
          const a = (k / RING) * TAU, ca = Math.cos(a), sa = Math.sin(a);
          const o = (base + i * RING + k) * 3;
          const ox = side[0] * ca * w + up[0] * sa * h, oy = side[1] * ca * w + up[1] * sa * h, oz = side[2] * ca * w + up[2] * sa * h;
          hairPos[o] = p[0] + ox; hairPos[o + 1] = p[1] + oy; hairPos[o + 2] = p[2] + oz;
          // normal da elipse: (cos/w, sen/h)
          const n = norm([side[0] * ca / w + up[0] * sa / h, side[1] * ca / w + up[1] * sa / h, side[2] * ca / w + up[2] * sa / h]);
          hairNor[o] = n[0]; hairNor[o + 1] = n[1]; hairNor[o + 2] = n[2];
        }
      }
    });
  }

  pose.x = 0; pose.y = 0; pose.z = 0;
  resetHair();
  buildHairMesh();
  // Babylon: na face da frente, cross(b - a, c - a) aponta para dentro; acerta a ordem uma vez
  {
    const [a, b, c] = [hairIdx[0], hairIdx[1], hairIdx[2]].map((i) => [hairPos[i * 3], hairPos[i * 3 + 1], hairPos[i * 3 + 2]]);
    const n = cross([b[0] - a[0], b[1] - a[1], b[2] - a[2]], [c[0] - a[0], c[1] - a[1], c[2] - a[2]]);
    const outN = [hairNor[hairIdx[0] * 3], hairNor[hairIdx[0] * 3 + 1], hairNor[hairIdx[0] * 3 + 2]];
    flip = dot(n, outN) > 0;
    if (flip) for (let i = 0; i < hairIdx.length; i += 3) { const tmp = hairIdx[i + 1]; hairIdx[i + 1] = hairIdx[i + 2]; hairIdx[i + 2] = tmp; }
  }
  const hair = createMeshFromData(engine, 'hair', hairPos, hairNor, new Uint32Array(hairIdx), undefined, undefined, undefined, hairCol);
  hair.material = hairMat;
  // as posições já estão no mundo: caixa grande para a sombra não cortar as mechas
  hair.boundMin = [-90, -5, -90];
  hair.boundMax = [90, 40, 90];
  meshes.push(hair);

  for (const m of meshes) { m.receiveShadows = true; shadowCasters.push(m); }
  addToScene(scene, root);
  addToScene(scene, hair);

  // ---------- física das mechas ----------
  const GRAV = -7;
  let last = null;
  function simulateHair(dt, time, wind) {
    const steps = 2, h = dt / steps;
    const coll = colliders.map(([c, r, onNeck]) => [toWorld(c, onNeck), r]);
    const wx = (Math.sin(time * 0.9) * 0.6 + 0.6) * wind, wz = Math.cos(time * 0.7) * 0.4 * wind;
    for (let step = 0; step < steps; step++) {
      for (const s of strands) {
        const pts = s.pts, prev = s.prev;
        pts[0] = toWorld(s.rest[0], s.onNeck);
        prev[0] = pts[0];
        for (let i = 1; i < SEG_N; i++) {
          const p = pts[i], q = prev[i];
          const vx = (p[0] - q[0]) * 0.985, vy = (p[1] - q[1]) * 0.985, vz = (p[2] - q[2]) * 0.985;
          prev[i] = [p[0], p[1], p[2]];
          const flutter = Math.sin(time * 6 + i * 0.7 + s.seg * 40) * 0.6 * wind;
          p[0] += vx + (wx + flutter) * h * h;
          p[1] += vy + GRAV * h * h;
          p[2] += vz + wz * h * h;
          // memória do penteado: puxa de leve para a pose de descanso (mais forte perto da raiz)
          const k = s.stiff * (1 - i / SEG_N) ** 2 + 0.008;
          const r = toWorld(s.rest[i], s.onNeck);
          p[0] += (r[0] - p[0]) * k; p[1] += (r[1] - p[1]) * k; p[2] += (r[2] - p[2]) * k;
        }
        for (let it = 0; it < 3; it++) {
          for (let i = 1; i < SEG_N; i++) {
            const a = pts[i - 1], b = pts[i];
            const dx = b[0] - a[0], dy = b[1] - a[1], dz = b[2] - a[2];
            const l = Math.hypot(dx, dy, dz) || 1e-6;
            const f = (l - s.seg) / l;
            if (i === 1) { b[0] -= dx * f; b[1] -= dy * f; b[2] -= dz * f; } else {
              a[0] += dx * f * 0.5; a[1] += dy * f * 0.5; a[2] += dz * f * 0.5;
              b[0] -= dx * f * 0.5; b[1] -= dy * f * 0.5; b[2] -= dz * f * 0.5;
            }
          }
          for (let i = 2; i < SEG_N; i++) {
            const p = pts[i];
            for (const [c, r] of coll) {
              const dx = p[0] - c[0], dy = p[1] - c[1], dz = p[2] - c[2];
              const d = Math.hypot(dx, dy, dz);
              if (d < r && d > 1e-6) { const f = r / d; p[0] = c[0] + dx * f; p[1] = c[1] + dy * f; p[2] = c[2] + dz * f; }
            }
            const g = terrainHeight(p[0], p[2]) + 0.03;
            if (p[1] < g) p[1] = g;
          }
        }
      }
    }
  }

  // ---------- animação ----------
  let phase = 0;
  let wingPhase = 0;
  let wingAmp = 0.08;
  let wingBase = 0.5;
  const hipRot = [0, 0, 0, 0], kneeRot = [0, 0, 0, 0];
  let modelY = 0, modelPitch = 0, neckRot = 0;
  return {
    root,
    resetHair,
    animate(dt, time, speed, onGround, vy, flying, swimming, pos, heading, wind = 1) {
      // nadando, as pernas pedalam mesmo parado
      const s = swimming ? Math.max(speed / (WALK_SPEED * SWIM_SLOWDOWN), 0.5) : Math.min(speed / WALK_SPEED, 1.4);
      phase += dt * (4.5 + speed * 1.05);
      const k = 1 - Math.exp(-14 * dt);
      const hipT = [0, 0, 0, 0], kneeT = [0, 0, 0, 0];
      let neckT;
      if (onGround || swimming) {
        // trote: pares diagonais; a perna que avança dobra o joelho
        legs.forEach((leg, i) => {
          const ph = phase + (i === 0 || i === 3 ? 0 : Math.PI);
          hipT[i] = Math.sin(ph) * 0.42 * s;
          kneeT[i] = Math.max(0, -Math.cos(ph)) * (leg.front ? 1.25 : 0.9) * s;
        });
        modelY = swimming ? Math.sin(time * 2.5) * 0.06 : Math.abs(Math.sin(phase)) * 0.06 * s;
        modelPitch += (0 - modelPitch) * k;
        neckT = Math.sin(phase * 2) * 0.05 * s + Math.sin(time * 1.3) * 0.025;
      } else {
        // no ar: patas da frente dobradas, de trás esticadas para trás
        hipT.splice(0, 4, -0.55, -0.55, 0.45, 0.45);
        kneeT.splice(0, 4, 1.6, 1.6, 0.7, 0.7);
        modelY *= 1 - k;
        modelPitch += (clamp(-vy * 0.03, -0.3, 0.3) - modelPitch) * k;
        neckT = flying ? 0.12 : 0.05;
      }
      legs.forEach((leg, i) => {
        hipRot[i] += (hipT[i] - hipRot[i]) * k;
        kneeRot[i] += (kneeT[i] - kneeRot[i]) * k;
        leg.hip.rotation.x = hipRot[i];
        leg.knee.rotation.x = kneeRot[i];
      });
      neckRot += (neckT - neckRot) * (1 - Math.exp(-8 * dt));
      model.position.y = modelY;
      model.rotation.x = modelPitch;
      neck.rotation.x = neckRot;

      // voando: batida forte; planando: asas abertas; no chão: quase paradas
      const [freq, amp, base] = flying ? [16, 0.75, 0.35] : swimming ? [3, 0.05, 0.7] : onGround ? [2, 0.08, 0.5] : [5, 0.12, 0.2];
      wingPhase += dt * freq;
      wingAmp += (amp - wingAmp) * k;
      wingBase += (base - wingBase) * k;
      const angle = wingBase + Math.sin(wingPhase) * wingAmp;
      for (const { wing, side } of wings) wing.rotation.set(0.3, side * 0.3, side * angle);

      // crina e cauda
      Object.assign(pose, { x: pos.x, y: pos.y, z: pos.z, heading, modelY, pitch: modelPitch, neck: neckRot });
      if (last && Math.hypot(pos.x - last.x, pos.y - last.y, pos.z - last.z) > 3) resetHair();
      last = { x: pos.x, y: pos.y, z: pos.z };
      simulateHair(Math.min(dt, 1 / 30), time, wind);
      buildHairMesh();
      updateMeshPositions(engine, hair, hairPos);
      updateMeshNormals(engine, hair, hairNor);
    },
  };
}
