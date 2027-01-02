// One finite system that contains the behaviour of EVERY size n at once.
// Write a number of machines c as its share d*c/n, a real number between 0 and d. All guards and network promises only ask whether a share is above a whole number
// (need*n < d*c  <=>  need < d*c/n), whether a group is empty, and (for `most`) which of two groups is larger. So remember of each share only its position:
// position 2k means exactly k, position 2k+1 means strictly between k and k+1. A field becomes a "cell": the positions of its three shares.
// A step is allowed here if SOME real shares in those positions allow it. Real shares include all fractions c/n, so every step of every size n is included.
// The system may contain steps that no n has. Hence: "nothing found" against this system is a statement about all n; "broken" is not, by itself.
#pragma once
#include "core.hpp"

struct Q { long long p, q; Q(long long a = 0, long long b = 1) { __int128 x = a, y = b; set(x, y); }
  void set(__int128 x, __int128 y) { if (y < 0) x = -x, y = -y; __int128 a = x < 0 ? -x : x, b = y; while (b) { __int128 t = a % b; a = b; b = t; } if (a == 0) a = 1; x /= a; y /= a;
    const __int128 L = (__int128)1 << 62; if (x > L || x < -L || y > L) { fprintf(stderr, "rational overflow\n"); abort(); } p = (long long)x; q = (long long)y; }
  int sg() const { return (p > 0) - (p < 0); } };
inline Q operator+(Q a, Q b) { Q r; r.set((__int128)a.p * b.q + (__int128)b.p * a.q, (__int128)a.q * b.q); return r; }
inline Q operator-(Q a, Q b) { Q r; r.set((__int128)a.p * b.q - (__int128)b.p * a.q, (__int128)a.q * b.q); return r; }
inline Q operator*(Q a, Q b) { Q r; r.set((__int128)a.p * b.p, (__int128)a.q * b.q); return r; }
inline Q operator/(Q a, Q b) { Q r; r.set((__int128)a.p * b.q, (__int128)a.q * b.p); return r; }

// Is there x >= 0 with all these conditions? Exact: simplex over fractions, maximising the slack t of the strict conditions.
struct Cond { vector<int> a; int b; char type; };   // 'l': a.x <= b, 's': a.x < b, 'e': a.x = b
struct LP {
  int nv; vector<Cond> C; u64 solved = 0;
  void add(vector<int> a, char type, int b) { a.resize(nv); C.push_back({a, b, type}); }
  // share (a linear form) is at this position
  void at(const vector<int>& a, int pos) { if (pos % 2 == 0) { add(a, 'e', pos / 2); return; } add(a, 's', (pos + 1) / 2); vector<int> m = a; for (auto& x : m) x = -x; add(m, 's', -(pos / 2)); }
  bool ok() const {
    vector<vector<Q>> A; vector<Q> b; int N = nv + 1; bool strict = false;            // last variable is t
    for (auto& c : C) { vector<Q> r; for (int x : c.a) r.push_back(Q(x)); r.push_back(Q(c.type == 's')); strict |= c.type == 's'; A.push_back(r); b.push_back(Q(c.b));
      if (c.type == 'e') { for (auto& x : r) x = Q(0) - x; A.push_back(r); b.push_back(Q(-c.b)); } }
    { vector<Q> r(N, Q(0)); r[nv] = Q(1); A.push_back(r); b.push_back(Q(1)); }
    // dictionary simplex, Bland's rule; column N is the auxiliary variable of phase 1
    int M = A.size(); vector<int> nb(N + 1), bs(M); for (int j = 0; j <= N; j++) nb[j] = j; for (int i = 0; i < M; i++) bs[i] = N + 1 + i;
    for (auto& r : A) { for (auto& x : r) x = Q(0) - x; r.push_back(Q(1)); }           // basic = b + sum (-a) x + x0
    auto pivot = [&](int l, int e, vector<vector<Q>*> objs, vector<Q*> cons) { Q p = A[l][e]; // row l: bs = b + ... + p*x_e
      Q inv = Q(1) / p; for (int j = 0; j <= N; j++) if (j != e) A[l][j] = Q(0) - A[l][j] * inv; A[l][e] = inv; b[l] = Q(0) - b[l] * inv;
      auto sub = [&](vector<Q>& r, Q& c) { Q f = r[e]; if (f.sg() == 0) return; r[e] = Q(0); for (int j = 0; j <= N; j++) if (A[l][j].sg()) r[j] = r[j] + f * A[l][j]; c = c + f * b[l]; };
      for (int i = 0; i < M; i++) if (i != l) sub(A[i], b[i]);
      for (size_t k = 0; k < objs.size(); k++) sub(*objs[k], *cons[k]);
      swap(nb[e], bs[l]); };
    auto solve = [&](vector<Q>& z, Q& c, vector<vector<Q>*> objs, vector<Q*> cons, int banned) { while (true) { int e = -1; for (int j = 0; j <= N; j++) if (nb[j] != banned && z[j].sg() > 0 && (e < 0 || nb[j] < nb[e])) e = j;
        if (e < 0) return; int l = -1; Q best; for (int i = 0; i < M; i++) if (A[i][e].sg() < 0) { Q r = b[i] / (Q(0) - A[i][e]); if (l < 0 || (r - best).sg() < 0 || ((r - best).sg() == 0 && bs[i] < bs[l])) { l = i; best = r; } }
        if (l < 0) { fprintf(stderr, "unbounded\n"); abort(); } pivot(l, e, objs, cons); } (void)c; };
    vector<Q> z2(N + 1, Q(0)); z2[nv] = Q(1); Q c2(0);                                 // real goal: maximise t
    vector<Q> z1(N + 1, Q(0)); z1[N] = Q(-1); Q c1(0);                                 // phase 1: maximise -x0
    int l = 0; for (int i = 1; i < M; i++) if ((b[i] - b[l]).sg() < 0) l = i;
    if (b[l].sg() < 0) { pivot(l, N, {&z1, &z2}, {&c1, &c2}); solve(z1, c1, {&z1, &z2}, {&c1, &c2}, -1); if (c1.sg() < 0) return false;
      for (int i = 0; i < M; i++) if (bs[i] == N) { int e = -1; for (int j = 0; j <= N; j++) if (A[i][j].sg()) { e = j; break; } if (e >= 0) pivot(i, e, {&z1, &z2}, {&c1, &c2}); } }
    if (!strict) return true;
    solve(z2, c2, {&z2}, {&c2}, N);
    return c2.sg() > 0;
  }
};
inline int posOf(int d, int n, int c) { return d * c % n ? 2 * (d * c / n) + 1 : 2 * (d * c / n); }   // position of c machines out of n

struct Cells { int d; vector<array<int, 3>> cell; map<array<int, 3>, int> id; };
inline Cells cellsOf(int d) { Cells K; K.d = d; for (int a = 0; a <= 2 * d; a++) for (int b = 0; b <= 2 * d; b++) for (int e = 0; e <= 2 * d; e++) { LP L; L.nv = 3; L.at({1, 0, 0}, a); L.at({0, 1, 0}, b); L.at({0, 0, 1}, e); L.add({1, 1, 1}, 'e', d);
    if (L.ok()) { K.id[{a, b, e}] = K.cell.size(); K.cell.push_back({a, b, e}); } } return K; }

inline JInfo absJoint(const Cells& K, int m) {
  const int d = K.d, N = 2 * d + 1, C = K.cell.size(); vector<pair<int, int>> P; for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if (m >> (3 * y + z) & 1) P.push_back({y, z});
  const int k = P.size(); JInfo R; auto form = [&](auto f, int nv) { vector<int> a(nv, 0); for (int i = 0; i < k; i++) if (f(P[i])) a[i] = 1; return a; };
  auto closeW = [](int w) { int r = 0; for (int V = 0; V < 4; V++) if ((V & ~w) == 0) r |= 1 << V; return r; };
  auto marg = [&](LP& L, bool isY, int c) { for (int v = 0; v < 3; v++) L.at(form([&](auto p) { return (isY ? p.first : p.second) == v; }, L.nv), K.cell[c][v]); };
  auto total = [&](LP& L) { L.add(form([](auto) { return true; }, L.nv), 'e', d); };
  vector<char> okY(C), okZ(C); for (int c = 0; c < C; c++) for (int w = 0; w < 2; w++) { LP L; L.nv = k; total(L); marg(L, w, c); (w ? okY : okZ)[c] = L.ok(); }
  R.PP.assign(C, Bits{}); R.PND.assign(C, 0); R.PNU.assign(C, 0);
  for (int y = 0; y < C; y++) if (okY[y]) for (int z = 0; z < C; z++) if (okZ[z]) { LP L; L.nv = k; total(L); marg(L, true, y); marg(L, false, z); if (!L.ok()) continue;
    setb(R.PP[y], z); R.PND[y] |= closeW((K.cell[z][0] > 0) | (K.cell[z][1] > 0) << 1); if (K.cell[z][2] > 0) R.PNU[y] = 1; }
  // the new input is written directly. extra variables: t = old ones among the machines that write nothing, r = old ones among the others
  R.NPD.assign(N, vector<Bits>(N, Bits{})); R.NPU.assign(N, {vector<Bits>(2 * N, Bits{}), vector<Bits>(2 * N, Bits{})}); R.NND.assign(N, 0); R.NNU.assign(N, {0, 0});
  const int nv = k + 2, T = k, O = k + 1;
  auto base = [&](int s, int s2) { LP L; L.nv = nv; total(L); auto none = form([](auto p) { return p.first == 2; }, nv), some = form([](auto p) { return p.first < 2; }, nv), one = form([](auto p) { return p.first == 1; }, nv);
    vector<int> a(nv, 0); a[T] = a[O] = 1; L.at(a, s); a = one; a[T] += 1; L.at(a, s2);
    for (auto& x : none) x = -x; none[T] = 1; L.add(none, 'l', 0); for (auto& x : some) x = -x; some[O] = 1; L.add(some, 'l', 0); return L; };
  auto single = [&](LP& L, int i, int u) { // machine p had input u and picked pair i
    vector<int> a(nv, 0); a[i] = -1; L.add(a, 's', 0); int E = P[i].first == 2 ? T : O; a.assign(nv, 0);
    if (u) a[E] = -1; else { a = form([&](auto p) { return (p.first == 2) == (E == T); }, nv); for (auto& x : a) x = -x; a[E] = 1; } L.add(a, 's', 0); };
  for (int s = 0; s < N; s++) for (int s2 = 0; s2 < N; s2++) { if (!base(s, s2).ok()) continue;
    vector<array<int, 2>> who; for (int i = 0; i < k; i++) for (int u = 0; u < 2; u++) { LP L = base(s, s2); single(L, i, u); if (L.ok()) { who.push_back({i, u}); int u2 = P[i].first < 2 ? P[i].first : Size::stay(u); if (P[i].second == 2) R.NNU[s][u] |= 1u << (u2 * N + s2); } }
    for (int z = 0; z < C; z++) if (okZ[z]) { LP L = base(s, s2); marg(L, false, z); if (!L.ok()) continue; setb(R.NPD[s][s2], z);
      int w = closeW((K.cell[z][0] > 0) | (K.cell[z][1] > 0) << 1); for (int W = 0; W < 4; W++) if (w >> W & 1) R.NND[s] |= 1ull << (W * N + s2);
      for (auto [i, u] : who) { int u2 = P[i].first < 2 ? P[i].first : Size::stay(u); if (has(R.NPU[s][u][u2 * N + s2], z)) continue; LP M = base(s, s2); marg(M, false, z); single(M, i, u); if (M.ok()) setb(R.NPU[s][u][u2 * N + s2], z); } } }
  return R;
}

inline Size allSizes(int d) {
  auto K = make_shared<Cells>(cellsOf(d)); Size Z; Z.abs = true; Z.d = d; Z.n = 2 * d; Z.C = K->cell.size(); Z.comp = K->cell; const int N = 2 * d + 1; assert(Z.C <= 192 && 4 * N <= 64);
  for (int M = 1; M < 8; M++) for (int x = 0; x < Z.C; x++) { auto& c = K->cell[x]; int sup = (c[0] > 0) | (c[1] > 0) << 1 | (c[2] > 0) << 2; if ((sup & ~M) == 0) Z.in[M].push_back(x); }
  for (int s = 0; s < N; s++) Z.inputComp.push_back(K->id.at({2 * d - s, s, 0}));
  Z.reg.assign(Z.C, vector<vector<Heard>>(d + 1));
  for (int x = 0; x < Z.C; x++) for (int hear = -1; hear < d; hear++) for (Heard h : {Heard{0, 0, 0}, Heard{1, 0, 0}, Heard{0, 1, 0}, Heard{1, 1, 0}, Heard{1, 2, 0}}) for (int lev = 0; lev <= 2 * d; lev++) {
    LP L; L.nv = 6; for (int v = 0; v < 3; v++) { vector<int> a(6, 0); a[v] = 1; L.at(a, K->cell[x][v]); a[v] = -1; a[3 + v] = 1; L.add(a, 'l', 0); } L.add({1, 1, 1, 0, 0, 0}, 'e', d);   // shares x0 x1 x-, heard h0 h1 h-
    if (hear >= 0) L.add({0, 0, 0, -1, -1, -1}, 's', -hear);
    if (h.h0) L.add({0, 0, 0, -1, 0, 0}, 's', 0); else L.add({0, 0, 0, 1, 0, 0}, 'e', 0);
    if (h.h1) L.add({0, 0, 0, 0, -1, 0}, 's', 0); else L.add({0, 0, 0, 0, 1, 0}, 'e', 0);
    if (h.h0 && h.h1) { if (h.h1 == 2) L.add({0, 0, 0, 1, -1, 0}, 's', 0); else L.add({0, 0, 0, -1, 1, 0}, 'l', 0); }
    L.at({0, 0, 0, 1, 1, 0}, lev); if (L.ok()) { h.lev = lev; Z.reg[x][hear + 1].push_back(h); } }
  // new inputs from a menu: everything from the lowest to the highest possible share
  Z.upd.resize(N); Z.updp.resize(N);
  for (int s = 0; s < N; s++) { for (int F = 0; F < 256; F++) { Z.upd[s][F] = 0; Z.updp[s][0][F] = Z.updp[s][1][F] = 0; }
    for (int M = 1; M < 8; M++) { auto can = [&](int u, int u2) { return Size::can(u, u2, M); }; bool keep1 = !can(1, 0), all1 = !can(0, 0), some1 = can(1, 1), new1 = can(0, 1);
      int lo = all1 ? (keep1 ? 2 * d : 2 * d - s) : (keep1 ? s : 0), hi = new1 ? (some1 ? 2 * d : 2 * d - s) : (some1 ? s : 0);
      u32 r = 0; for (int t = lo; t <= hi; t++) r |= 1u << t;
      u32 pr[2] = {0, 0}; for (int u = 0; u < 2; u++) if (Z.valid(s, u)) for (int u2 = 0; u2 < 2; u2++) if (can(u, u2)) for (int t = lo; t <= hi; t++) if (Z.valid(t, u2)) pr[u] |= 1u << (u2 * N + t);
      for (int F = 0; F < 256; F++) if (F >> M & 1) { Z.upd[s][F] |= r; Z.updp[s][0][F] |= pr[0]; Z.updp[s][1][F] |= pr[1]; } } }
  Z.absJ = [K](int m) { return absJoint(*K, m); };
  return Z;
}
