// Escultura por campos de distância (SDF): cada peça é uma forma simples e elas se fundem
// suavemente. A malha sai do campo por "surface nets", com normais pelo gradiente e cor por vértice.

// ---------- formas ----------
const len3 = (x, y, z) => Math.sqrt(x * x + y * y + z * z);

// elipsoide (aproximação de Inigo Quilez)
export function ellipsoid([cx, cy, cz], [rx, ry, rz]) {
  return (x, y, z) => {
    const px = (x - cx) / rx, py = (y - cy) / ry, pz = (z - cz) / rz;
    const k0 = len3(px, py, pz);
    const k1 = len3(px / rx, py / ry, pz / rz);
    return k1 === 0 ? -Math.min(rx, ry, rz) : (k0 * (k0 - 1)) / k1;
  };
}

// cone arredondado: esfera de raio r1 em a, esfera de raio r2 em b e o tronco entre elas
export function roundCone([ax, ay, az], [bx, by, bz], r1, r2) {
  const bax = bx - ax, bay = by - ay, baz = bz - az;
  const l2 = bax * bax + bay * bay + baz * baz;
  const rr = r1 - r2;
  const a2 = l2 - rr * rr;
  const il2 = 1 / l2;
  return (x, y, z) => {
    const pax = x - ax, pay = y - ay, paz = z - az;
    const yy = pax * bax + pay * bay + paz * baz;
    const zz = yy - l2;
    const cx = pax * l2 - bax * yy, cy = pay * l2 - bay * yy, cz = paz * l2 - baz * yy;
    const x2 = cx * cx + cy * cy + cz * cz;
    const y2 = yy * yy * l2;
    const z2 = zz * zz * l2;
    const k = Math.sign(rr) * rr * rr * x2;
    if (Math.sign(zz) * a2 * z2 > k) return Math.sqrt(x2 + z2) * il2 - r2;
    if (Math.sign(yy) * a2 * y2 < k) return Math.sqrt(x2 + y2) * il2 - r1;
    return (Math.sqrt(x2 * a2 * il2) + yy * rr) * il2 - r1;
  };
}

// achata uma forma num eixo (penas, por exemplo); a distância continua conservadora
export function squash(d, sx, sy, sz) {
  const m = Math.max(sx, sy, sz);
  return (x, y, z) => d(x * sx, y * sy, z * sz) / m;
}

// corta tudo abaixo de uma altura (a sola do casco)
export function cutBelow(d, h) {
  return (x, y, z) => Math.max(d(x, y, z), h - y);
}

// união suave (polinomial): k é o tamanho da "solda" entre as peças
const smin = (a, b, k) => {
  const h = Math.max(k - Math.abs(a - b), 0) / k;
  return Math.min(a, b) - h * h * k * 0.25;
};

// ---------- escultura ----------
// parts: { d, color, k?, paint? } — color pode ser [r, g, b] ou (x, y, z) => [r, g, b];
// "paint" só pinta, não muda a forma
export function sculpt(parts) {
  const solids = parts.filter((p) => !p.paint);
  const field = (x, y, z) => {
    let d = solids[0].d(x, y, z);
    for (let i = 1; i < solids.length; i++) d = smin(d, solids[i].d(x, y, z), solids[i].k ?? 0.08);
    return d;
  };
  // a cor vem das peças mais próximas, misturadas de leve
  const colorAt = (x, y, z, out) => {
    let dmin = Infinity;
    const ds = parts.map((p) => {
      const d = p.d(x, y, z);
      if (d < dmin) dmin = d;
      return d;
    });
    let r = 0, g = 0, b = 0, wsum = 0;
    parts.forEach((p, i) => {
      const w = Math.exp(-(ds[i] - dmin) / (p.soft ?? 0.025));
      if (w < 1e-4) return;
      const c = typeof p.color === 'function' ? p.color(x, y, z) : p.color;
      r += c[0] * w; g += c[1] * w; b += c[2] * w; wsum += w;
    });
    out[0] = r / wsum; out[1] = g / wsum; out[2] = b / wsum;
  };
  return { field, colorAt };
}

// ---------- malha (surface nets) ----------
export function meshSculpt({ field, colorAt }, [x0, y0, z0], [x1, y1, z1], step) {
  const nx = Math.ceil((x1 - x0) / step) + 1;
  const ny = Math.ceil((y1 - y0) / step) + 1;
  const nz = Math.ceil((z1 - z0) / step) + 1;
  const idx = (i, j, k) => i + nx * (j + ny * k);
  const values = new Float32Array(nx * ny * nz);
  for (let k = 0; k < nz; k++) {
    for (let j = 0; j < ny; j++) {
      for (let i = 0; i < nx; i++) values[idx(i, j, k)] = field(x0 + i * step, y0 + j * step, z0 + k * step);
    }
  }

  const grad = (x, y, z, e) => {
    const gx = field(x + e, y, z) - field(x - e, y, z);
    const gy = field(x, y + e, z) - field(x, y - e, z);
    const gz = field(x, y, z + e) - field(x, y, z - e);
    const l = len3(gx, gy, gz) || 1;
    return [gx / l, gy / l, gz / l];
  };

  // um vértice por célula cortada pela superfície: média dos cruzamentos nas arestas
  const corners = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1], [1, 1, 1]];
  const edges = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 2], [1, 3], [4, 6], [5, 7], [0, 4], [1, 5], [2, 6], [3, 7]];
  const cellVert = new Int32Array((nx - 1) * (ny - 1) * (nz - 1)).fill(-1);
  const cidx = (i, j, k) => i + (nx - 1) * (j + (ny - 1) * k);
  const pos = [], nor = [], col = [];
  const v = new Float32Array(8);
  const c = [0, 0, 0];
  for (let k = 0; k < nz - 1; k++) {
    for (let j = 0; j < ny - 1; j++) {
      for (let i = 0; i < nx - 1; i++) {
        let inside = 0;
        for (let n = 0; n < 8; n++) {
          v[n] = values[idx(i + corners[n][0], j + corners[n][1], k + corners[n][2])];
          if (v[n] < 0) inside++;
        }
        if (inside === 0 || inside === 8) continue;
        let sx = 0, sy = 0, sz = 0, count = 0;
        for (const [a, b] of edges) {
          if ((v[a] < 0) === (v[b] < 0)) continue;
          const t = v[a] / (v[a] - v[b]);
          sx += corners[a][0] + (corners[b][0] - corners[a][0]) * t;
          sy += corners[a][1] + (corners[b][1] - corners[a][1]) * t;
          sz += corners[a][2] + (corners[b][2] - corners[a][2]) * t;
          count++;
        }
        let x = x0 + (i + sx / count) * step, y = y0 + (j + sy / count) * step, z = z0 + (k + sz / count) * step;
        // puxa o vértice para cima da superfície (deixa tudo mais liso)
        for (let it = 0; it < 2; it++) {
          const d = field(x, y, z);
          const [gx, gy, gz] = grad(x, y, z, step * 0.25);
          x -= gx * d; y -= gy * d; z -= gz * d;
        }
        cellVert[cidx(i, j, k)] = pos.length / 3;
        pos.push(x, y, z);
        nor.push(...grad(x, y, z, step * 0.5));
        colorAt(x, y, z, c);
        col.push(c[0], c[1], c[2], 1);
      }
    }
  }

  // um quadrado por aresta da grade que cruza a superfície, ligando as 4 células em volta
  const tris = [];
  const quad = (a, b, cc, d) => {
    if (a < 0 || b < 0 || cc < 0 || d < 0) return;
    tris.push(a, b, cc, a, cc, d);
  };
  for (let k = 1; k < nz - 1; k++) {
    for (let j = 1; j < ny - 1; j++) {
      for (let i = 0; i < nx - 1; i++) {
        if ((values[idx(i, j, k)] < 0) === (values[idx(i + 1, j, k)] < 0)) continue;
        quad(cellVert[cidx(i, j - 1, k - 1)], cellVert[cidx(i, j, k - 1)], cellVert[cidx(i, j, k)], cellVert[cidx(i, j - 1, k)]);
      }
    }
  }
  for (let k = 1; k < nz - 1; k++) {
    for (let j = 0; j < ny - 1; j++) {
      for (let i = 1; i < nx - 1; i++) {
        if ((values[idx(i, j, k)] < 0) === (values[idx(i, j + 1, k)] < 0)) continue;
        quad(cellVert[cidx(i - 1, j, k - 1)], cellVert[cidx(i, j, k - 1)], cellVert[cidx(i, j, k)], cellVert[cidx(i - 1, j, k)]);
      }
    }
  }
  for (let k = 0; k < nz - 1; k++) {
    for (let j = 1; j < ny - 1; j++) {
      for (let i = 1; i < nx - 1; i++) {
        if ((values[idx(i, j, k)] < 0) === (values[idx(i, j, k + 1)] < 0)) continue;
        quad(cellVert[cidx(i - 1, j - 1, k)], cellVert[cidx(i, j - 1, k)], cellVert[cidx(i, j, k)], cellVert[cidx(i - 1, j, k)]);
      }
    }
  }

  // Babylon: na face da frente, cross(b - a, c - a) aponta para dentro
  for (let t = 0; t < tris.length; t += 3) {
    const [a, b, cc] = [tris[t] * 3, tris[t + 1] * 3, tris[t + 2] * 3];
    const ux = pos[b] - pos[a], uy = pos[b + 1] - pos[a + 1], uz = pos[b + 2] - pos[a + 2];
    const wx = pos[cc] - pos[a], wy = pos[cc + 1] - pos[a + 1], wz = pos[cc + 2] - pos[a + 2];
    const cx = uy * wz - uz * wy, cy = uz * wx - ux * wz, cz = ux * wy - uy * wx;
    const n = cx * (nor[a] + nor[b] + nor[cc]) + cy * (nor[a + 1] + nor[b + 1] + nor[cc + 1]) + cz * (nor[a + 2] + nor[b + 2] + nor[cc + 2]);
    if (n > 0) { const tmp = tris[t + 1]; tris[t + 1] = tris[t + 2]; tris[t + 2] = tmp; }
  }

  return {
    positions: new Float32Array(pos),
    normals: new Float32Array(nor),
    colors: new Float32Array(col),
    indices: new Uint32Array(tris),
  };
}

// espelha uma malha no eixo X (asa esquerda a partir da direita)
export function mirrorX(m) {
  const positions = m.positions.slice(), normals = m.normals.slice(), indices = m.indices.slice();
  for (let i = 0; i < positions.length; i += 3) { positions[i] = -positions[i]; normals[i] = -normals[i]; }
  for (let t = 0; t < indices.length; t += 3) { const tmp = indices[t + 1]; indices[t + 1] = indices[t + 2]; indices[t + 2] = tmp; }
  return { ...m, positions, normals, indices };
}
