// Counting semantics of the voting language in ../Model.lean (core language, yes/no inputs).
// Everything here is about ONE size n. Machines are never listed one by one: a field is described by how many
// machines hold 0, 1 or nothing (a "composition").
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;

enum Pred { ANY = 0, MIN = 1, MOST = 2, ALL = 3 };
struct Guard { int need, pred; };                 // need is the numerator over d. For MOST it is 2k, so it must be even.
struct Net   { int hear, same; };                 // hear = -1: nothing promised
struct Round { Net w; Guard g; };
struct Fork  { Net w; Guard g, h; };              // one heard set fills two fields: g fills y (goes to the input), h fills z (goes to the decision)

// ---- the rules R3, R4, the network rule, and R2 ----
// Only for the side question "which rules does the result need?" (rules.cpp): bit 1 drops R3, bit 2 drops R4, bit 4 drops the network rule. Normally 0.
inline int& dropped() { static int r = 0; return r; }
inline bool fits(int d, bool onInputs, Net w, Guard g) {
  if (g.need >= d) return false;
  if (g.need == 0 && g.pred != ANY && !(dropped() & 2)) return false;
  if (g.pred == MOST && g.need % 2) return false;
  if ((g.pred == MIN || g.pred == MOST) && !onInputs && !(dropped() & 1)) return false;
  if (w.hear >= 0 && !(w.hear < d && (g.need == 0 || g.need == w.hear || (dropped() & 4)))) return false;
  return true;
}
inline bool le(Guard a, Guard b) { return a.need <= b.need && (a.pred == ANY || a.pred == b.pred || b.pred == ALL); }

// ---- menus: sets of things a machine may write. bit 1 = value 0, bit 2 = value 1, bit 4 = nothing ----
#ifdef PLANT_BUG_MOST
inline int mostOf(int h0, int h1) { return h0 <= h1 ? 2 : 1; }          // planted bug: a tie goes to 1
#else
inline int mostOf(int h0, int h1) { return h0 < h1 ? 2 : 1; }
#endif
inline int gives(int d, int n, Guard g, int h0, int h1) {
#ifdef PLANT_BUG_THRESHOLD
  if (!(g.need * n <= d * (h0 + h1)) || h0 + h1 == 0) return 4;          // planted bug: "at least" instead of "more than"
#else
  if (!(g.need * n < d * (h0 + h1))) return 4;
#endif
  int r = 0;
  switch (g.pred) {
    case ANY:  r = (h0 > 0 ? 1 : 0) | (h1 > 0 ? 2 : 0); break;
    case ALL:  r = (h1 == 0 ? 1 : 0) | (h0 == 0 ? 2 : 0); break;
    case MIN:  r = h0 > 0 ? 1 : 2; break;
    case MOST: r = mostOf(h0, h1); break;
  }
  return r ? r : 4;
}
// down[M] = all nonempty subsets of M, as a set of menus (bit i = menu i). If menu M is on offer, so is every subset.
inline const array<u8, 8>& downTab() {
  static const array<u8, 8> t = [] { array<u8, 8> t{}; for (int M = 1; M < 8; M++) for (int S = 1; S < 8; S++) if ((S & ~M) == 0) t[M] |= 1 << S; return t; }();
  return t;
}
// the maximal menus of a family that is closed under subsets
inline const array<vector<int>, 256>& maxTab() {
  static const array<vector<int>, 256> t = [] {
    array<vector<int>, 256> t;
    for (int F = 0; F < 256; F++) for (int M = 1; M < 8; M++) if (F >> M & 1) {
      bool top = true; for (int N = 1; N < 8; N++) if (N != M && (F >> N & 1) && (M & ~N) == 0) top = false;
      if (top) t[F].push_back(M); }
    return t; }();
  return t;
}

typedef array<u64, 3> Bits;                       // set of compositions, room for 192 (n <= 17)
inline void setb(Bits& b, int i) { b[i >> 6] |= 1ull << (i & 63); }
inline bool has(const Bits& b, int i) { return b[i >> 6] >> (i & 63) & 1; }

// What a fork can do with a given joint menu J (9 bits: pair (y,z) is bit 3*y+z, where 0,1 are values and 2 is nothing).
struct JInfo {
  vector<Bits> PP;                                // both fields travel on: for each composition of y, the possible compositions of z
  vector<u8> PND;                                 // z is the decision itself: for each composition of y, which sets of values can be decided (bit W, W a set: 1 = {0}, 2 = {1}, 3 = both)
  vector<u8> PNU;                                 // the same with machine p ending with z = nothing: is this composition of y possible?
  vector<vector<Bits>> NPD;                       // y is the new input itself: [old ones s][new ones s'] -> compositions of z
  vector<array<vector<Bits>, 2>> NPU;             // [s][old input u of p][u'*(n+1)+s'] -> compositions of z
  vector<u64> NND;                                // both direct: [s] -> bits W*(n+1)+s'
  vector<array<u32, 2>> NNU;                      // [s][u] -> bits u'*(n+1)+s', p ends with z = nothing
};

// One way to hear: h0 zeros, h1 ones. In the system for all sizes at once (allsizes.hpp) h0, h1 only carry "none / some / fewer", and lev is the position of the share h0+h1.
struct Heard { int h0, h1, lev; };

struct Size {
  int d, n, C; bool abs = false;                  // abs: the system for all sizes at once; then n+1 is just the number of input states
  vector<array<int, 3>> comp; vector<vector<int>> id;
  vector<int> in[8];                              // compositions that a menu can lead to
  vector<int> inputComp;                          // the inputs with s ones
  vector<array<u32, 256>> upd;                    // [s][family of menus] -> set of new numbers of ones
  vector<array<array<u32, 256>, 2>> updp;         // [s][u][family] -> bits u'*(n+1)+s'
  shared_ptr<map<int, JInfo>> jcache = make_shared<map<int, JInfo>>();   // shared between copies
  vector<vector<vector<Heard>>> reg;              // abs only: [x][hear+1] -> ways to hear
  function<JInfo(int)> absJ;                      // abs only

  Size() {}
  Size(int d_, int n_) : d(d_), n(n_) {
    id.assign(n + 1, vector<int>(n + 1, -1));
    for (int a = 0; a <= n; a++) for (int b = 0; a + b <= n; b++) { id[a][b] = comp.size(); comp.push_back({a, b, n - a - b}); }
    C = comp.size(); assert(C <= 192 && 4 * (n + 1) <= 64 && 2 * (n + 1) <= 32);
    for (int M = 1; M < 8; M++) for (int x = 0; x < C; x++) {
      int sup = (comp[x][0] ? 1 : 0) | (comp[x][1] ? 2 : 0) | (comp[x][2] ? 4 : 0);
      if ((sup & ~M) == 0) in[M].push_back(x);
    }
    for (int s = 0; s <= n; s++) inputComp.push_back(id[n - s][s]);
    upd.resize(n + 1); updp.resize(n + 1);
    for (int s = 0; s <= n; s++) {
      for (int F = 0; F < 256; F++) { upd[s][F] = 0; updp[s][0][F] = updp[s][1][F] = 0; }
      for (int M = 1; M < 8; M++) {
        u32 r = range(s, n - s, M);
        u32 pr[2] = {0, 0};
        for (int u = 0; u < 2; u++) {
          int o = s - u, z = n - 1 - o; if (o < 0 || z < 0) continue;
          u32 rest = range(o, z, M);
          for (int u2 = 0; u2 < 2; u2++) if (can(u, u2, M)) pr[u] |= (rest << u2) << (u2 * (n + 1));
        }
        for (int F = 0; F < 256; F++) if (F >> M & 1) { upd[s][F] |= r; updp[s][0][F] |= pr[0]; updp[s][1][F] |= pr[1]; }
      }
    }
  }
  // may a machine with old input u end with input u2 when it picks from menu M? Nothing written means the old one stays.
  static bool can(int u, int u2, int M) {
#ifdef PLANT_BUG_BLANK
    return (M >> u2 & 1) || (u2 == 0 && (M & 4));                        // planted bug: writing nothing resets the input to 0
#else
    return (M >> u2 & 1) || (u2 == u && (M & 4));
#endif
  }
  static u32 range(int ones, int zeros, int M) { // all numbers of ones that `ones` machines with 1 and `zeros` with 0 can end up with
    int lo = (can(1, 0, M) ? 0 : ones) + (can(0, 0, M) ? 0 : zeros), hi = (can(1, 1, M) ? ones : 0) + (can(0, 1, M) ? zeros : 0);
    u32 r = 0; for (int k = lo; k <= hi; k++) r |= 1u << k; return r;
  }
  bool valid(int s, int u) const { if (abs) return u ? s > 0 : s < n; int o = s - u; return o >= 0 && o <= n - 1; }

  // every way to hear a field of composition x when the network promises `hear`
  vector<Heard> ways(int x, int hear) const {
    if (abs) return reg[x][hear + 1];
    vector<Heard> o; auto [a, b, e] = comp[x];
    for (int i = 0; i <= a; i++) for (int j = 0; j <= b; j++) if (hear < 0 || hear * n < d * (i + j + e)) o.push_back({i, j, 0});   // best case: it also hears every silent machine
    return o; }
  int givesAt(Guard g, const Heard& h) const {
    if (!abs) return gives(d, n, g, h.h0, h.h1);
#if defined(PLANT_BUG_CELL)
    if (h.lev < 2 * g.need) return 4;             // planted bug: a share of exactly need/d counts as more than need/d
#elif defined(PLANT_BUG_CELL2)
    if (h.lev <= 2 * g.need + (g.need > 0)) return 4;   // planted bug: a share just above need/d counts as not enough
#else
    if (h.lev <= 2 * g.need) return 4;            // the share heard is not more than need/d
#endif
    return gives(1, 0, {0, g.pred}, h.h0, h.h1); }

  // all menus (closed under subsets) a round offers when the sent field has composition x
  u8 fam(Round r, int x) const {
    u8 F = 0; int un = 0;
    for (auto& q : ways(x, r.w.hear)) {
      int g = givesAt(r.g, q);
      if (r.w.same) F |= downTab()[g]; else un |= g;
    }
    return r.w.same ? F : downTab()[un];
  }
  // joint menus of a fork, maximal ones only
  vector<int> jfam(Fork f, int x) const {
    vector<int> J; int un = 0;
    for (auto& q : ways(x, f.w.hear)) {
      int g = givesAt(f.g, q), h = givesAt(f.h, q), m = 0;
      for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if ((g >> y & 1) && (h >> z & 1)) m |= 1 << (3 * y + z);
      if (f.w.same) J.push_back(m); else un |= m;
    }
    if (!f.w.same) return {un};
    sort(J.begin(), J.end()); J.erase(unique(J.begin(), J.end()), J.end());
    vector<int> K; for (int m : J) { bool top = true; for (int k : J) if (k != m && (m & ~k) == 0) top = false; if (top) K.push_back(m); }
    return K;
  }
  const JInfo& J(int m) { auto it = jcache->find(m); if (it != jcache->end()) return it->second; return (*jcache)[m] = abs ? absJ(m) : makeJ(m); }

  JInfo makeJ(int m) const {
    vector<pair<int, int>> P; for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if (m >> (3 * y + z) & 1) P.push_back({y, z});
    JInfo R; const int N = n + 1;
    auto closeW = [](int w) { int r = 0; for (int W = 0; W < 4; W++) if (w >> W & 1) for (int V = 0; V < 4; V++) if ((V & ~W) == 0) r |= 1 << V; return r; };
    { // PP: state (#y=0, #y=1, #z=0, #z=1)
      auto ix = [&](int a, int b, int c, int e) { return ((a * N + b) * N + c) * N + e; };
      vector<char> cur(N * N * N * N, 0), nx; cur[0] = 1;
      for (int i = 0; i < n; i++) { nx.assign(cur.size(), 0);
        for (int a = 0; a <= i; a++) for (int b = 0; a + b <= i; b++) for (int c = 0; c <= i; c++) for (int e = 0; c + e <= i; e++) if (cur[ix(a, b, c, e)])
          for (auto [y, z] : P) nx[ix(a + (y == 0), b + (y == 1), c + (z == 0), e + (z == 1))] = 1;
        cur.swap(nx); }
      R.PP.assign(C, Bits{});
      for (int a = 0; a <= n; a++) for (int b = 0; a + b <= n; b++) for (int c = 0; c <= n; c++) for (int e = 0; c + e <= n; e++) if (cur[ix(a, b, c, e)]) setb(R.PP[id[a][b]], id[c][e]);
    }
    { // PN: state (#y=0, #y=1, set of values decided)
      auto run = [&](int k) { vector<char> cur(N * N * 4, 0), nx; cur[0] = 1;
        for (int i = 0; i < k; i++) { nx.assign(cur.size(), 0);
          for (int a = 0; a <= i; a++) for (int b = 0; a + b <= i; b++) for (int W = 0; W < 4; W++) if (cur[(a * N + b) * 4 + W])
            for (auto [y, z] : P) nx[((a + (y == 0)) * N + b + (y == 1)) * 4 + (W | (z < 2 ? 1 << z : 0))] = 1;
          cur.swap(nx); }
        return cur; };
      R.PND.assign(C, 0); R.PNU.assign(C, 0);
      auto all = run(n), rest = run(n - 1);
      for (int a = 0; a <= n; a++) for (int b = 0; a + b <= n; b++) { int w = 0; for (int W = 0; W < 4; W++) if (all[(a * N + b) * 4 + W]) w |= 1 << W; R.PND[id[a][b]] = closeW(w); }
      for (int a = 0; a < n; a++) for (int b = 0; a + b < n; b++) for (int W = 0; W < 4; W++) if (rest[(a * N + b) * 4 + W])
        for (auto [y, z] : P) if (z == 2) R.PNU[id[a + (y == 0)][b + (y == 1)]] = 1;
    }
    { // NP: state (#new ones, #z=0, #z=1)
      auto run = [&](int ones, int zeros) { vector<char> cur(N * N * N, 0), nx; cur[0] = 1;
        for (int i = 0; i < ones + zeros; i++) { nx.assign(cur.size(), 0); int u = i < ones ? 1 : 0;
          for (int t = 0; t <= i; t++) for (int c = 0; c <= i; c++) for (int e = 0; c + e <= i; e++) if (cur[(t * N + c) * N + e])
            for (auto [y, z] : P) { int u2 = y < 2 ? y : stay(u); nx[((t + u2) * N + c + (z == 0)) * N + e + (z == 1)] = 1; }
          cur.swap(nx); }
        return cur; };
      R.NPD.assign(N, vector<Bits>(N, Bits{})); R.NPU.assign(N, {vector<Bits>(2 * N, Bits{}), vector<Bits>(2 * N, Bits{})});
      for (int s = 0; s <= n; s++) {
        auto all = run(s, n - s);
        for (int t = 0; t <= n; t++) for (int c = 0; c <= n; c++) for (int e = 0; c + e <= n; e++) if (all[(t * N + c) * N + e]) setb(R.NPD[s][t], id[c][e]);
        for (int u = 0; u < 2; u++) if (valid(s, u)) { auto rest = run(s - u, n - 1 - (s - u));
          for (int t = 0; t < n; t++) for (int c = 0; c < n; c++) for (int e = 0; c + e < n; e++) if (rest[(t * N + c) * N + e])
            for (auto [y, z] : P) { int u2 = y < 2 ? y : stay(u); setb(R.NPU[s][u][u2 * N + t + u2], id[c + (z == 0)][e + (z == 1)]); } }
      }
    }
    { // NN: state (#new ones, set of values decided)
      auto run = [&](int ones, int zeros) { vector<char> cur(N * 4, 0), nx; cur[0] = 1;
        for (int i = 0; i < ones + zeros; i++) { nx.assign(cur.size(), 0); int u = i < ones ? 1 : 0;
          for (int t = 0; t <= i; t++) for (int W = 0; W < 4; W++) if (cur[t * 4 + W])
            for (auto [y, z] : P) { int u2 = y < 2 ? y : stay(u); nx[(t + u2) * 4 + (W | (z < 2 ? 1 << z : 0))] = 1; }
          cur.swap(nx); }
        return cur; };
      R.NND.assign(N, 0); R.NNU.assign(N, {0, 0});
      for (int s = 0; s <= n; s++) {
        auto all = run(s, n - s);
        for (int t = 0; t <= n; t++) { int w = 0; for (int W = 0; W < 4; W++) if (all[t * 4 + W]) w |= 1 << W; w = closeW(w);
          for (int W = 0; W < 4; W++) if (w >> W & 1) R.NND[s] |= 1ull << (W * N + t); }
        for (int u = 0; u < 2; u++) if (valid(s, u)) { auto rest = run(s - u, n - 1 - (s - u));
          for (int t = 0; t < n; t++) for (int W = 0; W < 4; W++) if (rest[t * 4 + W])
            for (auto [y, z] : P) if (z == 2) { int u2 = y < 2 ? y : stay(u); R.NNU[s][u] |= 1u << (u2 * N + t + u2); } }
      }
    }
    return R;
  }
  static int stay(int u) { return can(u, u, 4) ? u : 0; }

  // ---- chains of rounds ----
  // A chain from a field to the inputs: for each composition of the field, the menus its last round offers (8 bits).
  void famOf(Round r, u8* f) const { for (int x = 0; x < C; x++) f[x] = fam(r, x); }
  // Put one round in front: first round offers fr[x], the rest of the chain has signature f.
  void prefix(const u8* fr, const u8* f, u8* out) const {
    u8 T[8] = {0}; for (int M = 1; M < 8; M++) for (int z : in[M]) T[M] |= f[z];
    for (int x = 0; x < C; x++) { u8 r = 0; for (int M : maxTab()[fr[x]]) r |= T[M]; out[x] = r; }
  }
  // What a menu family means for decisions. bit 0: this can happen at all; 1: somebody decides 0; 2: somebody decides 1; 3: both, in this phase; 4: machine p ends with nothing.
  u8 dec(u8 F) const { return 1 | (F >> 1 & 1 ? 2 : 0) | (F >> 2 & 1 ? 4 : 0) | ((F >> 3 & 1) && n >= 2 ? 8 : 0) | (F >> 4 & 1 ? 16 : 0); }
};

// A phase as a pair of relations on the inputs.
struct Rel {
  u64 D[16];                                      // [s] -> bits W*(n+1)+s' (W = set of values decided by somebody in this phase, closed under subsets)
  u32 U[16][2];                                   // [s][u] -> bits u'*(n+1)+s' (machine p has input u and does not decide)
  Rel() { memset(this, 0, sizeof *this); }
};

// ---- explicit phases, used for validation; the search uses the same building blocks ----
struct PhaseSpec { vector<Round> stem; int kind = 0; Fork f{}; vector<Round> a, b; };   // kind 0 = apart, 1 = fork; an empty path is `none`

inline vector<u8> chain(const Size& Z, const vector<Round>& P) { // signature of a path to the inputs
  vector<u8> f(Z.C), fr(Z.C), o(Z.C); Z.famOf(P.back(), f.data());
  for (int i = (int)P.size() - 2; i >= 0; i--) { Z.famOf(P[i], fr.data()); Z.prefix(fr.data(), f.data(), o.data()); f = o; }
  return f;
}
inline vector<u8> toDec(const Size& Z, vector<u8> f) { for (auto& t : f) t = Z.dec(t); return f; }

// From a set of source compositions and a fixed old input s, add everything the split can do to the relation.
inline void addSplit(Size& Z, const PhaseSpec& ph, int x, int s, Rel& R, const vector<u8>* A, const vector<u8>* B) {
  const int N = Z.n + 1;
  auto levels = [&](u8 bits, u8 F) { // decisions `bits` together with input menus F
    for (int W = 0; W < 4; W++) if (bits >> W & 1) R.D[s] |= (u64)Z.upd[s][F] << (W * N);
    if (bits >> 4 & 1) for (int u = 0; u < 2; u++) R.U[s][u] |= Z.updp[s][u][F]; };
  if (ph.kind == 0) { levels(B ? (*B)[x] : (1 | 16), A ? (*A)[x] : 16); return; }
  auto orB = [&](const Bits& cz) { u8 r = 0; for (int z = 0; z < Z.C; z++) if (has(cz, z)) r |= (*B)[z]; return r; };
  for (int m : Z.jfam(ph.f, x)) { const JInfo& J = Z.J(m);
    if (A) for (int y = 0; y < Z.C; y++) { u8 bits = B ? orB(J.PP[y]) : (u8)(J.PND[y] | (J.PNU[y] ? 16 : 0)); if (bits) levels(bits, (*A)[y]); }
    else if (B) {
      for (int t = 0; t < N; t++) { u8 b = orB(J.NPD[s][t]); for (int W = 0; W < 4; W++) if (b >> W & 1) R.D[s] |= 1ull << (W * N + t); }
      for (int u = 0; u < 2; u++) for (int q = 0; q < 2 * N; q++) if (orB(J.NPU[s][u][q]) >> 4 & 1) R.U[s][u] |= 1u << q;
    } else { R.D[s] |= J.NND[s]; for (int u = 0; u < 2; u++) R.U[s][u] |= J.NNU[s][u]; }
  }
}
inline Rel phaseRel(Size& Z, const PhaseSpec& ph) {
  Rel R; vector<u8> A, B;
  if (!ph.a.empty()) A = chain(Z, ph.a);
  if (!ph.b.empty()) B = toDec(Z, chain(Z, ph.b));
  for (int s = 0; s <= Z.n; s++) {
    Bits src{}; setb(src, Z.inputComp[s]);
    for (auto r : ph.stem) { Bits o{}; for (int x = 0; x < Z.C; x++) if (has(src, x)) for (int M : maxTab()[Z.fam(r, x)]) for (int z : Z.in[M]) setb(o, z); src = o; }
    for (int x = 0; x < Z.C; x++) if (has(src, x)) addSplit(Z, ph, x, s, R, A.empty() ? nullptr : &A, B.empty() ? nullptr : &B);
  }
  return R;
}

// ---- images of sets of inputs under a phase ----
inline u64 imageD(int n, u64 D, const u64* rel) { const int N = n + 1; const u64 full = (1ull << N) - 1; u64 o = 0;
  for (int V = 0; V < 4; V++) for (u64 t = D >> (V * N) & full; t; t &= t - 1) { u64 r = rel[__builtin_ctzll(t)];
    for (int W = 0; W < 4; W++) o |= (r >> (W * N) & full) << ((V | W) * N); }
  return o; }
inline u32 imageU(int n, u32 U, const u32 (*rel)[2]) { const int N = n + 1; u32 o = 0;
  for (u32 t = U; t; t &= t - 1) { int q = __builtin_ctz(t); o |= rel[q % N][q / N]; } return o; }
inline u64 startD(int n) { return (1ull << (n + 1)) - 1; }
inline u32 startU(const Size& Z) { u32 r = 0; for (int s = 0; s <= Z.n; s++) for (int u = 0; u < 2; u++) if (Z.valid(s, u)) r |= 1u << (u * (Z.n + 1) + s); return r; }
inline bool bothD(int n, u64 D) { return D >> (3 * (n + 1)); }

// Verdict for an algorithm that repeats a list of phases for ever: (can two machines decide differently?, can some machine never decide?)
inline pair<bool, bool> verdict(Size& Z, const vector<PhaseSpec>& A) {
  vector<Rel> R; for (auto& p : A) R.push_back(phaseRel(Z, p));
  u64 D = startD(Z.n); set<u64> seen; bool differ = false;
  while (seen.insert(D).second) for (auto& r : R) { D = imageD(Z.n, D, r.D); if (bothD(Z.n, D)) differ = true; }
  u32 U = startU(Z); set<u32> su; bool hang = true;
  while (su.insert(U).second) for (auto& r : R) U = imageU(Z.n, U, r.U);
  hang = U != 0;
  return {differ, hang};
}

// The same for the list run once, followed by phases that do nothing (`apart none none`) for ever. This is the form in which the search reports algorithms.
inline pair<bool, bool> verdictOnce(Size& Z, const vector<PhaseSpec>& A) { u64 D = startD(Z.n); u32 U = startU(Z); bool differ = false;
  for (auto& p : A) { Rel r = phaseRel(Z, p); D = imageD(Z.n, D, r.D); U = imageU(Z.n, U, r.U); differ |= bothD(Z.n, D); } return {differ, U != 0}; }

// ---- text format: numbers separated by spaces ----
// algorithm = #phases, phases. phase = #stem rounds, rounds, kind, [hear same needG predG needH predH], #a, rounds, #b, rounds. round = hear same need pred.
inline Round readRound(istream& in) { Round r; in >> r.w.hear >> r.w.same >> r.g.need >> r.g.pred; return r; }
inline PhaseSpec readPhase(istream& in) { PhaseSpec p; int k; in >> k; while (k--) p.stem.push_back(readRound(in)); in >> p.kind;
  if (p.kind) in >> p.f.w.hear >> p.f.w.same >> p.f.g.need >> p.f.g.pred >> p.f.h.need >> p.f.h.pred;
  in >> k; while (k--) p.a.push_back(readRound(in)); in >> k; while (k--) p.b.push_back(readRound(in)); return p; }
inline vector<PhaseSpec> readAlg(istream& in) { int k; vector<PhaseSpec> A; if (!(in >> k)) return A; while (k--) A.push_back(readPhase(in)); return A; }
inline string show(Round r) { ostringstream o; o << r.w.hear << ' ' << r.w.same << ' ' << r.g.need << ' ' << r.g.pred; return o.str(); }
inline string show(const PhaseSpec& p) { ostringstream o; o << p.stem.size(); for (auto r : p.stem) o << ' ' << show(r); o << ' ' << p.kind;
  if (p.kind) o << ' ' << p.f.w.hear << ' ' << p.f.w.same << ' ' << p.f.g.need << ' ' << p.f.g.pred << ' ' << p.f.h.need << ' ' << p.f.h.pred;
  o << ' ' << p.a.size(); for (auto r : p.a) o << ' ' << show(r); o << ' ' << p.b.size(); for (auto r : p.b) o << ' ' << show(r); return o.str(); }

// is the whole algorithm legal? (every rule of Model.lean: fits for each round, one order of strictness for all guards)
inline bool legal(int d, const vector<PhaseSpec>& A) {
  vector<Guard> G; bool ok = true;
  auto path = [&](const vector<Round>& P, bool first) { for (size_t i = 0; i < P.size(); i++) { ok &= fits(d, first && i == 0, P[i].w, P[i].g); G.push_back(P[i].g); } };
  for (auto& p : A) { path(p.stem, true); bool on = p.stem.empty();
    if (p.kind) { ok &= fits(d, on, p.f.w, p.f.g) && fits(d, on, p.f.w, p.f.h); G.push_back(p.f.g); G.push_back(p.f.h); path(p.a, false); path(p.b, false); }
    else { path(p.a, on); path(p.b, on); } }
  for (auto a : G) for (auto b : G) ok &= le(a, b) || le(b, a);
  return ok;
}
