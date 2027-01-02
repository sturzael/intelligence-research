// Are the two constructions of the all-sizes system the same? abscmp d
#include "simple.hpp"
int main(int c, char** v) { (void)c; int d = atoi(v[1]); Size A = allSizes(d), B = allSizesSimple(d); printf("d=%d: cells %d and %d, same list: %d\n", d, A.C, B.C, (int)(A.comp == B.comp)); if (A.comp != B.comp) return 1;
  u64 same = 0, more = 0, less = 0; auto cmp = [&](u64 a, u64 b) { if (a == b) same++; else { if (b & ~a) more++; if (a & ~b) less++; } };
  auto code = [](const vector<Heard>& w) { u64 r[3] = {0, 0, 0}; for (auto& h : w) { int i = (h.h0 ? 1 : 0) + (h.h1 ? 2 : 0) + (h.h1 == 2 ? 1 : 0); i = i * 15 + h.lev; r[i >> 6] |= 1ull << (i & 63); } return array<u64, 3>{r[0], r[1], r[2]}; };
  for (int x = 0; x < A.C; x++) for (int h = 0; h <= d; h++) { auto p = code(A.reg[x][h]), q = code(B.reg[x][h]); for (int i = 0; i < 3; i++) cmp(p[i], q[i]); }
  printf("  ways to hear: same %llu, simple has more %llu, simple has less %llu\n", (unsigned long long)same, (unsigned long long)more, (unsigned long long)less); same = more = less = 0;
  for (int s = 0; s <= A.n; s++) for (int F = 0; F < 256; F++) { cmp(A.upd[s][F], B.upd[s][F]); for (int u = 0; u < 2; u++) cmp(A.updp[s][u][F], B.updp[s][u][F]); }
  printf("  input updates: same %llu, more %llu, less %llu\n", (unsigned long long)same, (unsigned long long)more, (unsigned long long)less); same = more = less = 0;
  vector<Guard> G; for (int k = 0; k < d; k++) for (int p = 0; p < 4; p++) if (fits(d, true, {-1, 0}, {k, p})) G.push_back({k, p});
  set<int> Js; for (int h = -1; h < d; h++) for (int w = 0; w < 2; w++) for (auto g : G) for (auto k : G) if (fits(d, true, {h, w}, g) && fits(d, true, {h, w}, k)) for (int x = 0; x < A.C; x++) for (int m : A.jfam({{h, w}, g, k}, x)) Js.insert(m);
  for (int m : Js) { const JInfo &P = A.J(m), &Q = B.J(m); for (int y = 0; y < A.C; y++) { for (int w = 0; w < 3; w++) cmp(P.PP[y][w], Q.PP[y][w]); cmp(P.PND[y], Q.PND[y]); cmp(P.PNU[y], Q.PNU[y]); }
    for (int s = 0; s <= A.n; s++) { cmp(P.NND[s], Q.NND[s]); for (auto t = 0u; t < P.NPD[s].size(); t++) for (int w = 0; w < 3; w++) cmp(P.NPD[s][t][w], Q.NPD[s][t][w]); for (int u = 0; u < 2; u++) { cmp(P.NNU[s][u], Q.NNU[s][u]); for (auto q = 0u; q < P.NPU[s][u].size(); q++) for (int w = 0; w < 3; w++) cmp(P.NPU[s][u][q][w], Q.NPU[s][u][q][w]); } } }
  printf("  joint steps (%zu joint menus): same %llu, more %llu, less %llu\n", Js.size(), (unsigned long long)same, (unsigned long long)more, (unsigned long long)less); return less > 0; }
