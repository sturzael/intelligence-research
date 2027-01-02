// Checks that the all-sizes system really contains every size: maps real states to positions and compares. abstest d maxn howmany seed [simple]
#include "simple.hpp"
int main(int c, char** v) { if (c < 5) return 2; int d = atoi(v[1]), top = atoi(v[2]), many = atoi(v[3]); mt19937 R(atoi(v[4])); auto pick = [&](int k) { return (int)(R() % k); };
  bool simple = c > 5; Size Z = simple ? allSizesSimple(d) : allSizes(d); Cells K = simple ? simpleCells(d) : cellsOf(d); printf("d=%d: %d cells, %s\n", d, Z.C, simple ? "positions only (simple.hpp)" : "exact linear programming (allsizes.hpp)"); vector<unique_ptr<Size>> S(top + 1); for (int n = 1; n <= top; n++) S[n] = make_unique<Size>(d, n);
  auto cell = [&](int n, int x) { auto c = S[n]->comp[x]; return K.id.at({posOf(d, n, c[0]), posOf(d, n, c[1]), posOf(d, n, c[2])}); };
  vector<Guard> G; for (int k = 0; k < d; k++) for (int p = 0; p < 4; p++) if (fits(d, true, {-1, 0}, {k, p})) G.push_back({k, p});
  // 1. rounds: every menu a real size offers is offered; and is every menu of the all-sizes system offered by some real size?
  u64 a = 0, bad = 0, extra = 0, ex2 = 0, b2 = 0, j2 = 0; set<int> Js;
  for (int h = -1; h < d; h++) for (int same = 0; same < 2; same++) for (auto g : G) if (fits(d, true, {h, same}, g)) { Round r{{h, same}, g}; bool inp = g.pred == MIN || g.pred == MOST; vector<u8> F(Z.C), H(Z.C, 0); Z.famOf(r, F.data());
      for (int n = 1; n <= top; n++) for (int x = 0; x < S[n]->C; x++) { if (inp && S[n]->comp[x][2]) continue; a++; u8 f = S[n]->fam(r, x); int q = cell(n, x); if (f & ~F[q]) bad++; H[q] |= f; }
      for (int q = 0; q < Z.C; q++) if (!(inp && K.cell[q][2])) if (F[q] & ~H[q]) extra++; }
  for (int h = -1; h < d; h++) for (int same = 0; same < 2; same++) for (auto g : G) for (auto k : G) if (fits(d, true, {h, same}, g) && fits(d, true, {h, same}, k) && (le(g, k) || le(k, g))) { Fork f{{h, same}, g, k}; bool inp = g.pred == MIN || g.pred == MOST || k.pred == MIN || k.pred == MOST;
      auto cl = [](vector<int> J) { bitset<512> o; for (int m : J) for (int s = m; s; s = (s - 1) & m) o[s] = 1; return o; };
      vector<bitset<512>> F(Z.C), H(Z.C); for (int q = 0; q < Z.C; q++) { auto J = Z.jfam(f, q); if (!(inp && K.cell[q][2])) for (int m : J) Js.insert(m); F[q] = cl(J); }
      for (int n = 1; n <= top; n++) for (int x = 0; x < S[n]->C; x++) { if (inp && S[n]->comp[x][2]) continue; j2++; auto t = cl(S[n]->jfam(f, x)); int q = cell(n, x); if ((t & ~F[q]).any()) b2++; H[q] |= t; }
      for (int q = 0; q < Z.C; q++) if (!(inp && K.cell[q][2])) if ((F[q] & ~H[q]).any()) ex2++; }
  printf("  menus: %llu compared, %llu missing from the all-sizes system, %llu (round, cell) pairs offer something no size up to %d offers\n", (unsigned long long)a, (unsigned long long)bad, (unsigned long long)extra, top);
  printf("  joint menus: %llu compared, %llu missing, %llu extra; %zu different joint menus\n", (unsigned long long)j2, (unsigned long long)b2, (unsigned long long)ex2, Js.size());
  // 2. what machines can do with a joint menu
  u64 jc = 0, jb = 0, je = 0; const int N = 2 * d + 1;
  for (int m : Js) { const JInfo& A = Z.J(m); JInfo H; H.PP.assign(Z.C, Bits{}); H.PND.assign(Z.C, 0); H.PNU.assign(Z.C, 0); H.NPD.assign(N, vector<Bits>(N, Bits{})); H.NPU.assign(N, {vector<Bits>(2 * N, Bits{}), vector<Bits>(2 * N, Bits{})}); H.NND.assign(N, 0); H.NNU.assign(N, {0, 0});
    for (int n = 1; n <= top; n++) { const JInfo& B = S[n]->J(m); int M = n + 1; auto tr = [&](const Bits& b) { Bits o{}; for (int z = 0; z < S[n]->C; z++) if (has(b, z)) setb(o, cell(n, z)); return o; }; auto orr = [&](Bits& x, const Bits& y) { for (int w = 0; w < 3; w++) x[w] |= y[w]; };
      for (int y = 0; y < S[n]->C; y++) { int q = cell(n, y); orr(H.PP[q], tr(B.PP[y])); H.PND[q] |= B.PND[y]; H.PNU[q] |= B.PNU[y]; }
      for (int s = 0; s <= n; s++) { int p = posOf(d, n, s); for (int t = 0; t <= n; t++) orr(H.NPD[p][posOf(d, n, t)], tr(B.NPD[s][t])); for (int W = 0; W < 4; W++) for (int t = 0; t <= n; t++) if (B.NND[s] >> (W * M + t) & 1) H.NND[p] |= 1ull << (W * N + posOf(d, n, t));
        for (int u = 0; u < 2; u++) for (int u2 = 0; u2 < 2; u2++) for (int t = 0; t <= n; t++) { orr(H.NPU[p][u][u2 * N + posOf(d, n, t)], tr(B.NPU[s][u][u2 * M + t])); if (B.NNU[s][u] >> (u2 * M + t) & 1) H.NNU[p][u] |= 1u << (u2 * N + posOf(d, n, t)); } } }
    auto cmp = [&](u64 real, u64 all) { jc++; if (real & ~all) jb++; if (all & ~real) je++; };
    for (int y = 0; y < Z.C; y++) { for (int w = 0; w < 3; w++) cmp(H.PP[y][w], A.PP[y][w]); cmp(H.PND[y], A.PND[y]); cmp(H.PNU[y], A.PNU[y]); }
    for (int s = 0; s < N; s++) { for (int t = 0; t < N; t++) for (int w = 0; w < 3; w++) cmp(H.NPD[s][t][w], A.NPD[s][t][w]); cmp(H.NND[s], A.NND[s]); for (int u = 0; u < 2; u++) { cmp(H.NNU[s][u], A.NNU[s][u]); for (int q = 0; q < 2 * N; q++) for (int w = 0; w < 3; w++) cmp(H.NPU[s][u][q][w], A.NPU[s][u][q][w]); } } }
  printf("  joint steps: %llu words compared, %llu with something missing from the all-sizes system, %llu with something no size up to %d has\n", (unsigned long long)jc, (unsigned long long)jb, (unsigned long long)je, top);
  // 3. whole random phases
  u64 pc = 0, pb = 0; for (int t = 0; t < many; t++) { PhaseSpec p; auto round = [&](bool on) { while (true) { Round r{{pick(d + 1) - 1, pick(2)}, G[pick(G.size())]}; if (fits(d, on, r.w, r.g)) return r; } };
    int k = pick(3); for (int i = 0; i < k; i++) p.stem.push_back(round(i == 0)); bool on = k == 0; p.kind = pick(3) > 0; if (p.kind) while (true) { p.f = {{pick(d + 1) - 1, pick(2)}, G[pick(G.size())], G[pick(G.size())]}; if (fits(d, on, p.f.w, p.f.g) && fits(d, on, p.f.w, p.f.h) && (le(p.f.g, p.f.h) || le(p.f.h, p.f.g))) break; }
    int x = pick(3), y = pick(3); for (int i = 0; i < x; i++) p.a.push_back(round(on && !p.kind && i == 0)); for (int i = 0; i < y; i++) p.b.push_back(round(on && !p.kind && i == 0));
    Rel A = phaseRel(Z, p); for (int n = 1; n <= top; n++) { Rel B = phaseRel(*S[n], p); int M = n + 1; pc++; bool b = false; for (int s = 0; s <= n; s++) { int q = posOf(d, n, s); for (int W = 0; W < 4; W++) for (int e = 0; e <= n; e++) if (B.D[s] >> (W * M + e) & 1) b |= !(A.D[q] >> (W * N + posOf(d, n, e)) & 1);
          for (int u = 0; u < 2; u++) for (int u2 = 0; u2 < 2; u2++) for (int e = 0; e <= n; e++) if (B.U[s][u] >> (u2 * M + e) & 1) b |= !(A.U[q][u] >> (u2 * N + posOf(d, n, e)) & 1); } pb += b; } }
  printf("  random phases: %llu (phase, size) pairs compared, %llu not contained in the all-sizes system\n", (unsigned long long)pc, (unsigned long long)pb);
  return bad || b2 || jb || pb; }
