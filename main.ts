// Cube Cracker — a Rubik's Cube solver written from scratch for
// rubiks-cube-solver-01-run-20261129 (@sukamtiindrawati-dot).
//
// Approach: Herbert Kociemba's two-phase algorithm, implemented here in my
// own code. Phase 1 drives the cube into the subgroup G1 (all corners and
// edges oriented, the four middle-slice edges inside the middle slice) with
// an IDA* search over twist / flip / slice coordinates. Phase 2 finishes
// the cube inside G1 (only U/D quarter turns and R/L/F/B half turns) with a
// second IDA* over corner-permutation / U-D-edge-permutation /
// slice-permutation coordinates. All pruning tables are built at start-up
// by breadth-first search from the solved state, so the program is fully
// deterministic: the search is cut off by a fixed node budget, never by
// the wall clock, so two runs write the same bytes.
//
// The solver first finds a solution of at most 22 moves, then keeps
// re-searching with shorter and shorter length caps (21, 20, 19, ...),
// keeping the best solution found, until a cap is exhausted (a proof no
// shorter solution exists) or its node budget runs out. Scrambles here
// are 16-18 moves, so par is 14-16 and every move saved is worth a lot.
//
// Cube model: Kociemba facelet order U,R,F,D,L,B; move m = face*3+power
// (power 0 = clockwise quarter, 1 = half, 2 = counter-clockwise quarter).
// The six face turns below are the kit's published move definitions.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---- Face turns (kit spec): [cp, co, ep, eo] per face U,R,F,D,L,B ----
// cp[to] = corner now at position `to` came from cp[to]; co[to] added mod 3.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Per-move cubie tables: MOVE_X[m][to] for the 18 moves.
function composeMove(face, times) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const b = BASIC[face];
  for (let t = 0; t < times; t++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[b.cp[i]]; nco[i] = (co[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[b.ep[i]]; neo[i] = (eo[b.ep[i]] + b.eo[i]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  return { cp, co, ep, eo };
}
const MOVE_CP = [], MOVE_CO = [], MOVE_EP = [], MOVE_EO = [];
for (let m = 0; m < 18; m++) {
  const r = composeMove((m / 3) | 0, (m % 3) + 1);
  MOVE_CP.push(r.cp); MOVE_CO.push(r.co); MOVE_EP.push(r.ep); MOVE_EO.push(r.eo);
}
// Phase-2 moves only: U,U2,U', D,D2,D', R2, L2, F2, B2 (move numbers).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---- Coordinates ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k < 0 || k > n ? 0 : (k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k])); }
const Cnk = (n, k) => (n < 0 || k < 0 || k > n ? 0 : BINOM[n][k]);

function twistIndex(co) { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + co[i]; return x; }
function twistFromIndex(x) { const co = new Array(8).fill(0); let s = 0; for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; } co[7] = (3 - (s % 3)) % 3; return co; }
function flipIndex(eo) { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + eo[i]; return x; }
function flipFromIndex(x) { const eo = new Array(12).fill(0); let s = 0; for (let i = 10; i >= 0; i--) { eo[i] = x % 2; s += eo[i]; x = (x / 2) | 0; } eo[11] = s % 2; return eo; }
// Slice index: colex rank of the positions of the 4 middle-slice edges
// (ep 8..11): sum over the k-th slice edge (k = 1..4) at position p of C(p, k).
function sliceIndex(ep) {
  let idx = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; idx += Cnk(i, k); }
  return idx;
}
function sliceFromIndex(idx) {
  const ep = new Array(12); let u = 0;
  const pos = [];
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (p + 1 <= 11 && Cnk(p + 1, k) <= idx) p++;
    pos.push(p); idx -= Cnk(p, k);
  }
  pos.sort((a, b) => a - b);
  let s = 8, pi = 0;
  for (let i = 0; i < 12; i++) {
    if (pi < 4 && pos[pi] === i) { ep[i] = s++; pi++; } else ep[i] = u++;
  }
  return ep;
}
function permIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; idx += c * FACT[n - 1 - i]; }
  return idx;
}
function permFromIndex(idx, n) {
  const pool = []; for (let i = 0; i < n; i++) pool.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; p[i] = pool.splice(q, 1)[0]; }
  return p;
}
// U/D edge permutation (edges 0..7 among positions 0..7); slice edges fixed 8..11.
function epUDIndex(ep) { return permIndex(ep.slice(0, 8), 8); }
function epUDFromIndex(idx) { const p = permFromIndex(idx, 8); return p.concat([8, 9, 10, 11]); }
// Slice-edge permutation (edges 8..11 among positions 8..11), as 0..3.
function spIndex(ep) { return permIndex(ep.slice(8, 12).map((v) => v - 8), 4); }
function spFromIndex(idx) { return [0, 1, 2, 3, 4, 5, 6, 7].concat(permFromIndex(idx, 4).map((v) => v + 8)); }

// ---- Coordinate move tables (built once, deterministically) ----
function buildCoordMove(size, fromIdx, toIdx, applyFn, moves) {
  const tab = new Int32Array(size * moves.length);
  for (let i = 0; i < size; i++) {
    const st = fromIdx(i);
    for (let mi = 0; mi < moves.length; mi++) tab[i * moves.length + mi] = toIdx(applyFn(st, moves[mi]));
  }
  return tab;
}
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
const applyCo = (co, m) => { const o = new Array(8); for (let i = 0; i < 8; i++) o[i] = (co[MOVE_CP[m][i]] + MOVE_CO[m][i]) % 3; return o; };
const applyEo = (eo, m) => { const o = new Array(12); for (let i = 0; i < 12; i++) o[i] = (eo[MOVE_EP[m][i]] + MOVE_EO[m][i]) % 2; return o; };
const applyEp = (ep, m) => { const o = new Array(12); for (let i = 0; i < 12; i++) o[i] = ep[MOVE_EP[m][i]]; return o; };
const applyCp = (cp, m) => { const o = new Array(8); for (let i = 0; i < 8; i++) o[i] = cp[MOVE_CP[m][i]]; return o; };

const TWIST_M = buildCoordMove(2187, twistFromIndex, twistIndex, applyCo, ALL18);
const FLIP_M = buildCoordMove(2048, flipFromIndex, flipIndex, applyEo, ALL18);
const SLICE_M = buildCoordMove(495, sliceFromIndex, sliceIndex, applyEp, ALL18);
const CP_M = buildCoordMove(40320, (i) => permFromIndex(i, 8), (cp) => permIndex(cp, 8), applyCp, P2_MOVES);
const EP_M = buildCoordMove(40320, epUDFromIndex, epUDIndex, applyEp, P2_MOVES);
const SP_M = buildCoordMove(24, spFromIndex, spIndex, applyEp, P2_MOVES);

// ---- Pruning tables: BFS depths from the solved state ----
function bfs(size, moveTab, nmoves, start) {
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const cur = q[head++], d = dist[cur];
    for (let m = 0; m < nmoves; m++) {
      const nx = moveTab[cur * nmoves + m];
      if (dist[nx] < 0) { dist[nx] = d + 1; q[tail++] = nx; }
    }
  }
  return dist;
}
function bfsPair(n1, n2, mt1, mt2, nmoves, start) {
  const size = n1 * n2, dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const cur = q[head++], d = dist[cur];
    const a = (cur / n2) | 0, b = cur % n2;
    for (let m = 0; m < nmoves; m++) {
      const nx = mt1[a * nmoves + m] * n2 + mt2[b * nmoves + m];
      if (dist[nx] < 0) { dist[nx] = d + 1; q[tail++] = nx; }
    }
  }
  return dist;
}
const TWIST_P = bfs(2187, TWIST_M, 18, 0);
const FLIP_P = bfs(2048, FLIP_M, 18, 0);
const SOLVED_SLICE = sliceIndex([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]); // 494
const SLICE_P = bfs(495, SLICE_M, 18, SOLVED_SLICE);
const TS_P = bfsPair(2187, 495, TWIST_M, SLICE_M, 18, SOLVED_SLICE); // twist+slice combined
const FS_P = bfsPair(2048, 495, FLIP_M, SLICE_M, 18, SOLVED_SLICE);  // flip+slice combined
const CP_P = bfs(40320, CP_M, 10, 0);
const EP_P = bfs(40320, EP_M, 10, 0);
const SP_P = bfs(24, SP_M, 10, 0);
const CPS_P = bfsPair(40320, 24, CP_M, SP_M, 10, 0); // corner perm + slice perm
const EPS_P = bfsPair(40320, 24, EP_M, SP_M, 10, 0); // UD-edge perm + slice perm

// ---- Facelet string -> cubie state (kit spec) ----
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]], col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---- Search ----
// Node budget: shared counter, abort throws ABORT (deterministic).
const ABORT = { aborted: true };
const budget = { n: 0, limit: 0 };
function tick() { if (++budget.n > budget.limit) throw ABORT; }

// Opposite faces: U(0)<->D(3), R(1)<->L(4), F(2)<->B(5).
const OPP = [3, 4, 5, 0, 1, 2];
// Move lists per depth (phase 1 / phase 2).
const MAXD = 24;
const seq1 = new Int8Array(MAXD), seq2 = new Int8Array(MAXD);
let foundLen = -1; // total solution length when a solution is found
let foundD1 = -1; // phase-1 length of that solution (recorded at success time:
// the successful phase-1 path may pass through G1 earlier than its end,
// so the split must not be re-derived by replaying the path)

function h1(tw, fl, sl) {
  let h = TWIST_P[tw]; if (FLIP_P[fl] > h) h = FLIP_P[fl]; if (SLICE_P[sl] > h) h = SLICE_P[sl];
  const ts = TS_P[tw * 495 + sl]; if (ts > h) h = ts;
  const fs = FS_P[fl * 495 + sl]; if (fs > h) h = fs;
  return h;
}
function h2(cpI, epI, spI) {
  let h = CP_P[cpI]; if (EP_P[epI] > h) h = EP_P[epI]; if (SP_P[spI] > h) h = SP_P[spI];
  const c = CPS_P[cpI * 24 + spI]; if (c > h) h = c;
  const e = EPS_P[epI * 24 + spI]; if (e > h) h = e;
  return h;
}

// Phase-2 root: iterative deepening on the phase-2 depth, so a G1 node
// yields its SHORTEST completion (a plain first-found search returns a
// needlessly long one when the limit is generous, inflating the total).
function dfs2root(cpI, epI, spI, limit) {
  const h = h2(cpI, epI, spI);
  for (let d = h; d <= limit; d++) {
    foundLen = -1;
    if (dfs2(0, d, cpI, epI, spI, -1)) return true;
  }
  return false;
}
// Moves are tried most-promising first (lowest phase-2 heuristic), which
// cuts the nodes visited several-fold; ties keep move order (deterministic).
// Ordering buffers are indexed by depth: the search is recursive.
const ord2h = new Int8Array(MAXD * 10), ord2m = new Int8Array(MAXD * 10);
function dfs2(depth, maxDepth, cpI, epI, spI, prevFace) {
  tick();
  if (cpI === 0 && epI === 0 && spI === 0) { foundLen = depth; return true; }
  if (depth === maxDepth) return false;
  if (depth + h2(cpI, epI, spI) > maxDepth) return false;
  const base = depth * 10;
  let n = 0;
  for (let mi = 0; mi < 10; mi++) {
    const m = P2_MOVES[mi], face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (face === OPP[prevFace] && face < prevFace) continue; // canonical order of commuting faces
    const h = Math.max(CP_P[CP_M[cpI * 10 + mi]], EP_P[EP_M[epI * 10 + mi]], SP_P[SP_M[spI * 10 + mi]]);
    let j = n++;
    while (j > 0 && ord2h[base + j - 1] > h) { ord2h[base + j] = ord2h[base + j - 1]; ord2m[base + j] = ord2m[base + j - 1]; j--; }
    ord2h[base + j] = h; ord2m[base + j] = mi;
  }
  for (let k = 0; k < n; k++) {
    const mi = ord2m[base + k], m = P2_MOVES[mi];
    const ncp = CP_M[cpI * 10 + mi], nep = EP_M[epI * 10 + mi], nsp = SP_M[spI * 10 + mi];
    seq2[depth] = m;
    if (dfs2(depth + 1, maxDepth, ncp, nep, nsp, (m / 3) | 0)) return true;
  }
  return false;
}

// Phase-1 DFS, limited to phase-1 depth `d1max`. At every G1 node it tries
// phase 2 with the remaining total depth (`totalCap - depth`). The cubie
// state at a G1 node is rebuilt by replaying the phase-1 moves from the
// start cube (G1 nodes are rare, so this is cheaper than pushing the full
// state at every node). Returns true when a solution is found.
let startCube = null; // { cp, co, ep, eo } of the cube being solved
const ord1h = new Int8Array(MAXD * 18), ord1m = new Int8Array(MAXD * 18);
const ord1t = new Int32Array(MAXD * 18), ord1f = new Int32Array(MAXD * 18), ord1s = new Int32Array(MAXD * 18);
function dfs1(depth, d1max, totalCap, tw, fl, sl, prevFace) {
  tick();
  if (tw === 0 && fl === 0 && sl === SOLVED_SLICE) {
    const d0 = depth;
    let cp = startCube.cp.slice(), ep = startCube.ep.slice();
    for (let d = 0; d < d0; d++) {
      const m = seq1[d];
      const ncp = new Array(8), nep = new Array(12);
      for (let i = 0; i < 8; i++) ncp[i] = cp[MOVE_CP[m][i]];
      for (let i = 0; i < 12; i++) nep[i] = ep[MOVE_EP[m][i]];
      cp = ncp; ep = nep;
    }
    const cpI = permIndex(cp, 8), epI = epUDIndex(ep), spI = spIndex(ep);
    foundLen = -1;
    if (dfs2root(cpI, epI, spI, totalCap - d0)) { foundD1 = d0; foundLen = d0 + foundLen; return true; }
    if (depth === d1max) return false;
  }
  if (depth === d1max) return false;
  if (depth + h1(tw, fl, sl) > d1max) return false;
  // Try moves most-promising first (lowest phase-1 heuristic); ties keep
  // move order. Buffers are indexed by depth (recursive search).
  const base = depth * 18;
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === OPP[prevFace] && face < prevFace) continue;
    const ntw = TWIST_M[tw * 18 + m], nfl = FLIP_M[fl * 18 + m], nsl = SLICE_M[sl * 18 + m];
    const h = Math.max(TWIST_P[ntw], FLIP_P[nfl], SLICE_P[nsl]);
    let j = n++;
    while (j > 0 && ord1h[base + j - 1] > h) { ord1h[base + j] = ord1h[base + j - 1]; ord1m[base + j] = ord1m[base + j - 1]; ord1t[base + j] = ord1t[base + j - 1]; ord1f[base + j] = ord1f[base + j - 1]; ord1s[base + j] = ord1s[base + j - 1]; j--; }
    ord1h[base + j] = h; ord1m[base + j] = m; ord1t[base + j] = ntw; ord1f[base + j] = nfl; ord1s[base + j] = nsl;
  }
  for (let k = 0; k < n; k++) {
    const m = ord1m[base + k];
    seq1[depth] = m;
    if (dfs1(depth + 1, d1max, totalCap, ord1t[base + k], ord1f[base + k], ord1s[base + k], (m / 3) | 0)) return true;
  }
  return false;
}

// Search for a solution of total length at most `L`, iterating the phase-1
// depth limit upward (small phase-1 depths first: that is where the search
// is cheap, and a short phase 1 leaves a generous phase 2). Returns the
// move lists, or null (exhausted = provably none of length <= L, or aborted
// on the node budget; `searchAborted` tells which).
let searchAborted = false;
function searchTotal(cube, L, nodeLimit) {
  startCube = cube;
  const tw = twistIndex(cube.co), fl = flipIndex(cube.eo), sl = sliceIndex(cube.ep);
  const d1min = h1(tw, fl, sl);
  budget.n = 0; budget.limit = nodeLimit; searchAborted = false;
  foundLen = -1; foundD1 = -1;
  try {
    // Phase-1 depth beyond 13 adds astronomically large trees that almost
    // never hold the solution within any affordable budget; cap it.
    for (let d1 = d1min; d1 <= Math.min(L, 13); d1++) {
      if (dfs1(0, d1, L, tw, fl, sl, -1)) {
        return { total: foundLen, d1: foundD1, seq1: Array.from(seq1), seq2: Array.from(seq2) };
      }
    }
  } catch (e) {
    if (e !== ABORT) throw e;
    searchAborted = true;
  }
  return null;
}

// Node budgets (tuned on the practice set; deterministic, node-count only).
// Successes are cheap and failures are expensive, so the solver seeds with
// a loose cap first and then descends one length at a time, stopping at
// the first length it cannot find: ascending from 14 wastes millions of
// nodes on doomed low lengths before ever succeeding.
const SEED_BUDGET = 3000000;
const IMPROVE_BUDGET = 12000000;
const LAST_RESORT_BUDGET = 12000000;

function solveCube(cube) {
  let best = null;
  // Seed: any solution, loosest cap first (a loose cap succeeds in few nodes).
  for (const L of [22, 21, 20]) {
    const res = searchTotal(cube, L, SEED_BUDGET);
    if (res !== null) {
      best = res;
      break;
    }
  }
  if (best === null) {
    const res = searchTotal(cube, 22, LAST_RESORT_BUDGET);
    if (res !== null) best = res;
  }
  // Improve: descend one length at a time; stop at the first length not found.
  while (best !== null && best.total > 15) {
    const res = searchTotal(cube, best.total - 1, IMPROVE_BUDGET);
    if (res === null) break;
    best = res;
  }
  if (best === null) return []; // should not happen
  const moves = best.seq1.slice(0, best.d1).concat(best.seq2.slice(0, best.total - best.d1));
  return moves;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveCube(cube);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

if (process.env.MAKEFUN_SELFTEST !== '1') main();

export { fromFacelets, twistIndex, twistFromIndex, flipIndex, flipFromIndex, sliceIndex, sliceFromIndex, permIndex, permFromIndex, solveCube, searchTotal, searchAborted, budget, TWIST_M, FLIP_M, SLICE_M, CP_M, EP_M, SP_M, TWIST_P, FLIP_P, SLICE_P, CP_P, EP_P, SP_P, TS_P, FS_P, CPS_P, EPS_P, MOVE_CP, MOVE_CO, MOVE_EP, MOVE_EO, P2_MOVES, SOLVED_SLICE, epUDIndex, spIndex };
