// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
//
// My own implementation of Herbert Kociemba's two-phase algorithm, written
// from scratch for this bounty. Phase 1 drives the cube into the subgroup
// G1 (oriented corners and edges, middle-slice edges in the slice) with an
// IDA* search guided by exact pruning tables (corner twist, edge flip,
// slice combination). Phase 2 finishes inside G1 with a second IDA* search
// over its 10 moves, guided by exact corner-permutation, edge-permutation
// and slice-permutation tables. Several phase-1 solutions are tried at
// every depth and the shortest total is kept, which is what beats the
// house baseline: it stops at its first solution of at most 22 moves,
// while this solver keeps looking for a shorter one.
//
// All search budgets are node counts, never the wall clock, and no
// randomness is used anywhere, so two executions write identical bytes.
// Tables are built once at startup from the move definitions below.
//
// Usage: node main.ts  (reads MAKEFUN_INPUT_DIR or /input, writes
// MAKEFUN_OUTPUT_DIR or /output, one solution.txt per instance id.)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Cube model: cubie form (cp, co, ep, eo). The six quarter turns are the
// standard Kociemba definitions: cp[i] is the cubie now at position i, and
// co[i] / eo[i] the orientation added there.
// Corners: URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edges:   UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const BCP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const BCO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BEP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const BEO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Compose transforms: apply a, then b.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

const IDENTITY = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};

// The 18 moves: move m = face * 3 + power, power 0 = quarter, 1 = half,
// 2 = counter-quarter (so applying the basic turn power + 1 times).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const base = { cp: BCP[f], co: BCO[f], ep: BEP[f], eo: BEO[f] };
  MOVES.push(base);
  MOVES.push(composeMove(base, base));
  MOVES.push(composeMove(composeMove(base, base), base));
}
// The 10 moves of G1: U U2 U' D D2 D' R2 L2 F2 B2.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B

// ---------------------------------------------------------------------------
// Facelet string (Kociemba order: faces U R F D L B, nine facelets each).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parityOf(arr) {
  let inv = 0;
  for (let i = 0; i < arr.length; i++) for (let j = i + 1; j < arr.length; j++) if (arr[j] < arr[i]) inv++;
  return inv % 2;
}

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[fl[ori]], c1 = s[fl[(ori + 1) % 3]], c2 = s[fl[(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === c0 && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELET[i];
    const a = s[fl[0]], b = s[fl[1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  // A real cube has zero total corner twist, zero total edge flip (mod 2),
  // and corner and edge permutations of the same parity.
  if (co.reduce((a, b) => a + b, 0) % 3 !== 0) return null;
  if (eo.reduce((a, b) => a + b, 0) % 2 !== 0) return null;
  if (parityOf(cp) !== parityOf(ep)) return null;
  return { cp, co, ep, eo };
}

function applyMoveToState(st, m) {
  const mv = MOVES[m];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = st.cp[mv.cp[i]]; nco[i] = (st.co[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = st.ep[mv.ep[i]]; neo[i] = (st.eo[mv.ep[i]] + mv.eo[i]) % 2; }
  st.cp = ncp; st.co = nco; st.ep = nep; st.eo = neo;
}

function cloneState(st) {
  return { cp: st.cp.slice(), co: st.co.slice(), ep: st.ep.slice(), eo: st.eo.slice() };
}

// ---------------------------------------------------------------------------
// Coordinates. factorials and binomial coefficients for the encodings.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const COMB = [];
for (let n = 0; n <= 12; n++) {
  COMB.push(new Array(6).fill(0));
  COMB[n][0] = 1;
  for (let k = 1; k <= 5; k++) COMB[n][k] = (k > n ? 0 : COMB[n - 1][k - 1] + (COMB[n - 1][k] || 0));
}
const POW3 = [1, 3, 9, 27, 81, 243, 729];

const twistIdx = (co) => { let s = 0; for (let i = 0; i < 7; i++) s += co[i] * POW3[i]; return s; };
const flipIdx = (eo) => { let s = 0; for (let i = 0; i < 11; i++) s += eo[i] << i; return s; };
// Slice coordinate: which 4 of the 12 edge positions hold the middle-slice
// edges (FR FL BL BR, values 8..11). Normalised so the solved cube is 0.
function sliceIdx(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return 494 - (COMB[pos[0]][1] + COMB[pos[1]][2] + COMB[pos[2]][3] + COMB[pos[3]][4]);
}
function permIdx8(cp) {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function permIdx8ud(ep) {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function permIdx4(ep) {
  let idx = 0;
  for (let i = 0; i < 3; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}
function decodePerm8(idx) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  const cp = new Array(8);
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    cp[i] = avail.splice(d, 1)[0];
  }
  return cp;
}
function decodeSliceEp(s) {
  let raw = 494 - s;
  const pos = new Array(4);
  for (let j = 3; j >= 0; j--) {
    let p = j; // smallest possible position
    while (p + 1 <= 11 && COMB[p + 1][j + 1] <= raw) p++;
    pos[j] = p;
    raw -= COMB[p][j + 1];
  }
  const ep = new Array(12);
  let next = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) ep[i] = 8 + pos.indexOf(i);
    else ep[i] = next++;
  }
  return ep;
}

// ---------------------------------------------------------------------------
// Move tables on coordinates, then exact pruning (distance) tables by BFS.
let TW_M, FL_M, SL_M, CP_M, EP_M, SP_M;
let TW_D, FL_D, SL_D, CP_D, EP_D, SP_D;
let TWFL_D; // combined corner-twist + edge-flip distance (dominates both)

function bfs(size, table, nMoves, start) {
  const dist = new Int16Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = table[base + m];
      if (dist[ns] === -1) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}

function buildTables() {
  TW_M = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = new Array(8).fill(0);
    let tmp = t, sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = tmp % 3; sum += co[i]; tmp = (tmp / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      let s = 0;
      for (let i = 0; i < 7; i++) s += ((co[mv.cp[i]] + mv.co[i]) % 3) * POW3[i];
      TW_M[t * 18 + m] = s;
    }
  }
  FL_M = new Uint16Array(2048 * 18);
  for (let t = 0; t < 2048; t++) {
    const eo = new Array(12).fill(0);
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (t >> i) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      let s = 0;
      for (let i = 0; i < 11; i++) s += ((eo[mv.ep[i]] + mv.eo[i]) % 2) << i;
      FL_M[t * 18 + m] = s;
    }
  }
  SL_M = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const ep = decodeSliceEp(s);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      SL_M[s * 18 + m] = sliceIdx(nep);
    }
  }
  CP_M = new Uint16Array(40320 * 10);
  EP_M = new Uint16Array(40320 * 10);
  SP_M = new Uint8Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = decodePerm8(c);
    for (let gi = 0; gi < 10; gi++) {
      const mv = MOVES[G1[gi]];
      const ncp = new Array(8);
      for (let i = 0; i < 8; i++) ncp[i] = cp[mv.cp[i]];
      CP_M[c * 10 + gi] = permIdx8(ncp);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const cp = decodePerm8(e); // same factorial digits, over the 8 UD edges
    const ep = cp.concat([8, 9, 10, 11]);
    for (let gi = 0; gi < 10; gi++) {
      const mv = MOVES[G1[gi]];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      EP_M[e * 10 + gi] = permIdx8ud(nep);
    }
  }
  for (let s = 0; s < 24; s++) {
    const avail = [8, 9, 10, 11];
    const ep = [0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0];
    let tmp = s;
    for (let i = 0; i < 4; i++) {
      const f = FACT[3 - i];
      const d = (tmp / f) | 0;
      tmp -= d * f;
      ep[8 + i] = avail.splice(d, 1)[0];
    }
    for (let gi = 0; gi < 10; gi++) {
      const mv = MOVES[G1[gi]];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      SP_M[s * 10 + gi] = permIdx4(nep);
    }
  }
  TW_D = bfs(2187, TW_M, 18, 0);
  FL_D = bfs(2048, FL_M, 18, 0);
  SL_D = bfs(495, SL_M, 18, 0);
  CP_D = bfs(40320, CP_M, 10, 0);
  EP_D = bfs(40320, EP_M, 10, 0);
  SP_D = bfs(24, SP_M, 10, 0);
  buildTwistFlip();
}

// Combined corner-twist + edge-flip distance table: state (twist, flip)
// packed as twist * 2048 + flip. This dominates max(twist, flip) and is
// the heuristic that makes phase 1 cheap: a random cube sits at 7-8
// instead of 5, so the search has far less ground to make up.
function buildTwistFlip() {
  const N = 2187 * 2048;
  TWFL_D = new Uint8Array(N).fill(255);
  const q = new Int32Array(N);
  let head = 0, tail = 0;
  TWFL_D[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const d = TWFL_D[s] + 1;
    const twBase = (s >> 11) * 18;
    const flBase = (s & 2047) * 18;
    for (let m = 0; m < 18; m++) {
      const ns = TW_M[twBase + m] * 2048 + FL_M[flBase + m];
      if (TWFL_D[ns] === 255) { TWFL_D[ns] = d; q[tail++] = ns; }
    }
  }
}

// ---------------------------------------------------------------------------
// Search. Budgets are node counts only, so the run is deterministic.
// v2: budgets raised (the v1 run used only ~11 s of the 60 s wall, so the
// node budget, not the wall, was the binding constraint), more phase-1
// candidates are tried, and the phase-2 probe reaches further past the
// heuristic, since the true phase-2 distance is often h2+5..8.
const NODE_BUDGET = 40000000; // per cube, phase 1 + phase 2 together
const RESCUE_BUDGET = 50000000; // per cube, when the budgeted search found nothing
const P2_CAP = 1000000; // nodes spent on one phase-1 solution's phase 2
const K1 = 1000; // phase-1 solutions collected per depth: the first few are
// rarely the best, so many states are tried with a shallow phase-2 probe
const MAX_D1 = 12;
let nodes = 0;
let budget = NODE_BUDGET;
let over = false;
let p2Start = 0;
let p2Abort = false;

// Per-depth candidate buffers for ordered move search (reused, so the
// search allocates nothing while it runs). Depth never exceeds 22.
const MAXD = 24;
const cand1 = [];
const cand2 = [];
for (let d = 0; d < MAXD; d++) {
  cand1.push({ m: new Int8Array(18), h: new Int8Array(18), tw: new Int16Array(18), fl: new Int16Array(18), sl: new Int16Array(18) });
  cand2.push({ gi: new Int8Array(10), h: new Int8Array(10), cp: new Int32Array(10), ep: new Int32Array(10), sp: new Int8Array(10) });
}

// Phase 1: IDA* to G1. Collects up to K1 solutions of exactly `limit` moves.
// Moves are tried best-first (lowest resulting heuristic), which finds
// solutions far earlier than a fixed move order.
function dfs1(depth, limit, prevFace, tw, fl, sl, path, out) {
  nodes++;
  if (nodes > budget) { over = true; return; }
  const h = Math.max(TWFL_D[tw * 2048 + fl], SL_D[sl]);
  if (depth + h > limit) return;
  if (depth === limit) {
    if (tw === 0 && fl === 0 && sl === 0) out.push(path.slice());
    return;
  }
  const C = cand1[depth];
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === f && f < prevFace) continue;
    const ntw = TW_M[tw * 18 + m], nfl = FL_M[fl * 18 + m], nsl = SL_M[sl * 18 + m];
    const hh = Math.max(TWFL_D[ntw * 2048 + nfl], SL_D[nsl]);
    let j = n;
    while (j > 0 && C.h[j - 1] > hh) {
      C.m[j] = C.m[j - 1]; C.h[j] = C.h[j - 1]; C.tw[j] = C.tw[j - 1]; C.fl[j] = C.fl[j - 1]; C.sl[j] = C.sl[j - 1];
      j--;
    }
    C.m[j] = m; C.h[j] = hh; C.tw[j] = ntw; C.fl[j] = nfl; C.sl[j] = nsl;
    n++;
  }
  for (let i = 0; i < n; i++) {
    path.push(C.m[i]);
    dfs1(depth + 1, limit, (C.m[i] / 3) | 0, C.tw[i], C.fl[i], C.sl[i], path, out);
    path.pop();
    if (over || out.length >= K1) return;
  }
}

// Phase 2: a single depth-limited DFS inside G1 (not IDA* from the bottom:
// the failing low-depth passes of IDA* are what made phase 2 expensive).
// Returns true as soon as the path solves the cube, at any depth <= limit.
// Moves are tried best-first, as in phase 1.
function dfs2(depth, limit, prevFace, cpI, epI, spI, path) {
  nodes++;
  if (nodes > budget) { over = true; return false; }
  if (nodes - p2Start > P2_CAP) { p2Abort = true; return false; }
  if (cpI === 0 && epI === 0 && spI === 0) return true;
  if (depth === limit) return false;
  const h = Math.max(CP_D[cpI], EP_D[epI], SP_D[spI]);
  if (depth + h > limit) return false;
  const C = cand2[depth];
  let n = 0;
  for (let gi = 0; gi < 10; gi++) {
    const m = G1[gi];
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === f && f < prevFace) continue;
    const ncp = CP_M[cpI * 10 + gi], nep = EP_M[epI * 10 + gi], nsp = SP_M[spI * 10 + gi];
    const hh = Math.max(CP_D[ncp], EP_D[nep], SP_D[nsp]);
    let j = n;
    while (j > 0 && C.h[j - 1] > hh) {
      C.gi[j] = C.gi[j - 1]; C.h[j] = C.h[j - 1]; C.cp[j] = C.cp[j - 1]; C.ep[j] = C.ep[j - 1]; C.sp[j] = C.sp[j - 1];
      j--;
    }
    C.gi[j] = gi; C.h[j] = hh; C.cp[j] = ncp; C.ep[j] = nep; C.sp[j] = nsp;
    n++;
  }
  for (let i = 0; i < n; i++) {
    path.push(G1[C.gi[i]]);
    if (dfs2(depth + 1, limit, (G1[C.gi[i]] / 3) | 0, C.cp[i], C.ep[i], C.sp[i], path)) return true;
    path.pop();
    if (over || p2Abort) return false;
  }
  return false;
}

// Phase 2 for one phase-1 state. Shallow (deep=false): probe with a limit
// of h2 + 3, which is cheap and finds the short phase-2 solutions that make
// a good total; states needing longer are skipped (other phase-1 states are
// cheaper to try). Deep (deep=true): start at maxDepth and shorten
// top-down; expensive, so only used as a fallback when no solution exists.
function solvePhase2(cpI, epI, spI, maxDepth, startNodes, deep) {
  p2Start = startNodes;
  p2Abort = false;
  const h2 = Math.max(CP_D[cpI], EP_D[epI], SP_D[spI]);
  let best = null;
  let lim = deep ? maxDepth : Math.min(maxDepth, h2 + 6);
  const path = [];
  while (lim >= 0) {
    path.length = 0;
    p2Abort = false;
    if (!dfs2(0, lim, -1, cpI, epI, spI, path)) return best;
    best = path.slice();
    if (best.length === 0) return best;
    if (over) return best;
    lim = best.length - 1;
  }
  return best;
}

function solveCube(init, maxD1) {
  const tw0 = twistIdx(init.co), fl0 = flipIdx(init.eo), sl0 = sliceIdx(init.ep);
  const h0 = Math.max(TWFL_D[tw0 * 2048 + fl0], SL_D[sl0]);
  let best = null;
  let bestLen = 23;
  const cands = []; // phase-1 states tried, for the deep fallback
  for (let d1 = h0; d1 <= maxD1 && d1 < bestLen; d1++) {
    const out = [];
    dfs1(0, d1, -1, tw0, fl0, sl0, [], out);
    if (over) break;
    // Try the most promising phase-1 states first (lowest lower bound on
    // the total), so the best total is found early and the budget is spent
    // where it pays.
    const scored = [];
    for (const p1 of out) {
      if (d1 >= bestLen) break;
      const st = cloneState(init);
      for (const m of p1) applyMoveToState(st, m);
      const cpI = permIdx8(st.cp), epI = permIdx8ud(st.ep), spI = permIdx4(st.ep);
      const h2 = Math.max(CP_D[cpI], EP_D[epI], SP_D[spI]);
      scored.push({ p1, d1, cpI, epI, spI, h2 });
      cands.push({ p1, d1, cpI, epI, spI, h2 });
    }
    scored.sort((a, b) => a.h2 - b.h2);
    for (const c of scored) {
      const maxD2 = bestLen - c.d1 - 1;
      if (maxD2 < 0) continue;
      const startNodes = nodes;
      const p2 = solvePhase2(c.cpI, c.epI, c.spI, maxD2, startNodes, false);
      if (p2) {
        best = c.p1.concat(p2);
        bestLen = best.length;
        if (bestLen <= 14) return best;
      }
      if (over) break;
    }
    if (over) break;
  }
  if (!best && cands.length > 0) {
    // Deep fallback: no solution at all yet, so spend real work on the
    // most promising states (lowest lower bound on the total) to get one.
    cands.sort((a, b) => (a.d1 + a.h2) - (b.d1 + b.h2));
    for (const c of cands.slice(0, 12)) {
      const p2 = solvePhase2(c.cpI, c.epI, c.spI, 22 - c.d1, nodes, true);
      if (p2) { best = c.p1.concat(p2); bestLen = best.length; break; }
      if (over) break;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set.
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  let moves = [];
  if (cube) {
    nodes = 0;
    over = false;
    budget = NODE_BUDGET;
    let sol = solveCube(cube, MAX_D1);
    if (!sol) {
      // Rescue: same search with a larger (still node-counted) budget and a
      // deeper phase 1, so the instance is answered. Deterministic: still
      // no clock, no randomness.
      nodes = 0;
      over = false;
      budget = RESCUE_BUDGET;
      sol = solveCube(cube, 13);
    }
    moves = sol ?? [];
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
