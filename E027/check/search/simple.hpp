// The same system for all sizes at once, built a second way: no linear programming, only comparisons of positions.
// Everything here is a NECESSARY condition for a real step, so this system also contains every step of every size (possibly more). Independent of the solver in allsizes.hpp.
#pragma once
#include "allsizes.hpp"

// largest position that a sum of two shares at positions p and q can have: exact+exact is exact; open+open can pass one more whole number
inline int topSum(int p, int q) { return p % 2 && q % 2 ? p + q + 1 : p + q; }

inline Cells simpleCells(int d) { // positions (a,b,e) that can add up to d: between the smallest and the largest possible sum
  Cells K; K.d = d; for (int a = 0; a <= 2 * d; a++) for (int b = 0; b <= 2 * d; b++) for (int e = 0; e <= 2 * d; e++) { int lo = a / 2 + b / 2 + e / 2, open = a % 2 + b % 2 + e % 2;
    if (open == 0 ? lo == d : lo < d && d < lo + open) { K.id[{a, b, e}] = K.cell.size(); K.cell.push_back({a, b, e}); } } return K; }

inline JInfo simpleJoint(const Cells& K, int m) {
  const int d = K.d, N = 2 * d + 1, C = K.cell.size(); JInfo R; int nb[3] = {0, 0, 0}, bn[3] = {0, 0, 0}; for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if (m >> (3 * y + z) & 1) { nb[y] |= 1 << z; bn[z] |= 1 << y; }
  auto sum = [&](const array<int, 3>& c, int S) { return S == 0 ? 0 : S == 7 ? 2 * d : __builtin_popcount(S) == 1 ? c[__builtin_ctz(S)] : 2 * d - c[__builtin_ctz(7 & ~S)]; };
  auto fits2 = [&](const array<int, 3>& y, const array<int, 3>& z) { // the machines writing y in S all write a z that goes with S, and the other way round
    for (int S = 1; S < 8; S++) { int n1 = 0, n2 = 0; for (int i = 0; i < 3; i++) if (S >> i & 1) n1 |= nb[i], n2 |= bn[i]; if (sum(y, S) > sum(z, n1) || sum(z, S) > sum(y, n2)) return false; } return true; };
  auto levels = [](const array<int, 3>& z) { int w = (z[0] > 0) | (z[1] > 0) << 1, r = 0; for (int V = 0; V < 4; V++) if ((V & ~w) == 0) r |= 1 << V; return r; };
  R.PP.assign(C, Bits{}); R.PND.assign(C, 0); R.PNU.assign(C, 0); R.NPD.assign(N, vector<Bits>(N, Bits{})); R.NPU.assign(N, {vector<Bits>(2 * N, Bits{}), vector<Bits>(2 * N, Bits{})}); R.NND.assign(N, 0); R.NNU.assign(N, {0, 0});
  for (int y = 0; y < C; y++) { auto& Y = K.cell[y]; for (int z = 0; z < C; z++) { auto& Zc = K.cell[z]; if (!fits2(Y, Zc)) continue; int w = levels(Zc);
      setb(R.PP[y], z); R.PND[y] |= w; if (Zc[2] > 0) R.PNU[y] = 1;
      for (int s = 0; s < N; s++) for (int t = 0; t < N; t++) { // old share of ones s, new share t: all who wrote 1 have it, nobody who wrote 0 has it, and the rest did not change
          if (Y[1] > t || Y[0] > 2 * d - t || s > topSum(t, Y[0]) || t > topSum(s, Y[1])) continue;
          setb(R.NPD[s][t], z); for (int W = 0; W < 4; W++) if (w >> W & 1) R.NND[s] |= 1ull << (W * N + t);
          for (int yy = 0; yy < 3; yy++) for (int zz = 0; zz < 3; zz++) if ((m >> (3 * yy + zz) & 1) && Y[yy] > 0 && Zc[zz] > 0) for (int u = 0; u < 2; u++) { int u2 = yy < 2 ? yy : Size::stay(u); if ((u ? s == 0 : s == 2 * d) || (u2 ? t == 0 : t == 2 * d)) continue;
              setb(R.NPU[s][u][u2 * N + t], z); if (zz == 2) R.NNU[s][u] |= 1u << (u2 * N + t); } } } }
  return R;
}

inline Size allSizesSimple(int d) {
  auto K = make_shared<Cells>(simpleCells(d)); Size Z; Z.abs = true; Z.d = d; Z.n = 2 * d; Z.C = K->cell.size(); Z.comp = K->cell; const int N = 2 * d + 1; assert(Z.C <= 192 && 4 * N <= 64);
  for (int M = 1; M < 8; M++) for (int x = 0; x < Z.C; x++) { auto& c = K->cell[x]; int sup = (c[0] > 0) | (c[1] > 0) << 1 | (c[2] > 0) << 2; if ((sup & ~M) == 0) Z.in[M].push_back(x); }
  for (int s = 0; s < N; s++) Z.inputComp.push_back(K->id.at({2 * d - s, s, 0}));
  Z.reg.assign(Z.C, vector<vector<Heard>>(d + 1));
  for (int x = 0; x < Z.C; x++) for (int hear = -1; hear < d; hear++) for (int lev = 0; lev <= 2 * d; lev++) { auto [a, b, e] = K->cell[x];
    if (hear >= 0 && topSum(lev, e) <= 2 * hear) continue;                              // even with every silent machine it has not heard enough
    auto& out = Z.reg[x][hear + 1];
    if (lev == 0) { out.push_back({0, 0, 0}); continue; }
    if (lev <= a) out.push_back({1, 0, lev});
    if (lev <= b) out.push_back({0, 1, lev});
    if (a > 0 && b > 0 && lev <= 2 * d - e) { if (lev <= (a % 2 ? 2 * a + 1 : 2 * a)) out.push_back({1, 1, lev}); if (lev <= (b % 2 ? 2 * b + 1 : 2 * b - 1)) out.push_back({1, 2, lev}); } }
  Z.upd.resize(N); Z.updp.resize(N);
  for (int s = 0; s < N; s++) for (int F = 0; F < 256; F++) { u32 r = 0, pr[2] = {0, 0}; for (int M = 1; M < 8; M++) if (F >> M & 1) for (int t = 0; t < N; t++) {
        // can the share of ones go from s to t when everybody picks from M?
        bool up = M >> 1 & 1, dn = M & 1, st = M >> 2 & 1; bool ok = t == s ? (st || (up && dn) || (up && s == 2 * d) || (dn && s == 0)) : t > s ? (up && (dn || st || t == 2 * d)) : (dn && (up || st || t == 0));
        // one open interval holds many shares, so moving up or down a little can also end at the same position
        if (t == s && s % 2 && st) ok = true;
        if (!ok) continue; r |= 1u << t; for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) if (((M >> v & 1) || (v == u && st)) && Z.valid(s, u) && Z.valid(t, v)) pr[u] |= 1u << (v * N + t); }
      Z.upd[s][F] = r; Z.updp[s][0][F] = pr[0]; Z.updp[s][1][F] = pr[1]; }
  Z.absJ = [K](int m) { return simpleJoint(*K, m); };
  return Z;
}
