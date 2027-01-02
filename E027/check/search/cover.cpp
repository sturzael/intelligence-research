// Is the closed set of phases really complete, and is every member real?
//   forward : random explicit phases (long stems and paths) are evaluated with phaseRel (the function checked against naive.py) and looked up in the closed set.
//   backward: every kept phase is turned back into explicit rounds, evaluated with phaseRel, and compared with the stored relations. Also checked: it is legal.
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { // cover mode d m n howmany seed [noprune]
  if (c < 7) return 2;
  Mode mo = modeOf(v[1]); int d = atoi(v[2]), m = atoi(v[3]), n = atoi(v[4]); int many = atoi(v[5]); mt19937 R(atoi(v[6]));
  if (c > 7) PRUNE = false;
  auto pick = [&](int k) { return (int)(R() % k); };
  for (auto& G : chains(d)) { Search S(d, m, n, mo, G); bool hit = S.run(); int in = 0, out = 0, good = 0, bad = 0, ill = 0;
    auto mask = [&](Rel* r) { for (int i = 0; i < 2; i++) { if (!(S.track[i] & 15)) for (auto& x : r[i].D) x = 0; if (!(S.track[i] & 16)) for (auto& x : r[i].U) x[0] = x[1] = 0; } };
    for (int e : S.PF.tag) { PhaseSpec p = S.spec(S.P[e]); Rel r[2] = {phaseRel(S.Z[0], p), phaseRel(S.Z[1], p)}; mask(r); Rel q[2] = {S.P[e].r[0], S.P[e].r[1]}; mask(q);
      if (S.relKey(r) == S.relKey(q)) good++; else bad++; if (!legal(d, {p})) ill++; }
    auto round = [&](bool on) { while (true) { Round r{{pick(d + 1) - 1, pick(2)}, G[pick(G.size())]}; if (fits(d, on, r.w, r.g)) return r; } };
    set<vector<u64>> hitset;
    for (int t = 0; t < many; t++) { PhaseSpec p; int k = pick(4); for (int i = 0; i < k; i++) p.stem.push_back(round(i == 0)); bool on = k == 0; p.kind = pick(3) > 0;
      if (p.kind) while (true) { p.f = {{pick(d + 1) - 1, pick(2)}, G[pick(G.size())], G[pick(G.size())]}; if (fits(d, on, p.f.w, p.f.g) && fits(d, on, p.f.w, p.f.h)) break; }
      int a = pick(5), b = pick(5); for (int i = 0; i < a; i++) p.a.push_back(round(on && !p.kind && i == 0)); for (int i = 0; i < b; i++) p.b.push_back(round(on && !p.kind && i == 0));
      if (!legal(d, {p})) { puts("generator made an illegal phase"); return 1; }
      Rel r[2] = {phaseRel(S.Z[0], p), phaseRel(S.Z[1], p)}; mask(r); auto key = S.relKey(r);
      if (S.PF.covered(key)) in++; else { out++; if (out < 3) printf("  not covered: %s\n", show(p).c_str()); } hitset.insert(key); }
    printf("%s d=%d m=%d n=%d {%s} %s: kept phases %zu, search %s. backward: %d equal, %d different, %d illegal. forward: %d random phases found in the set, %d not (they had %zu different behaviours)\n",
      v[1], d, m, n, names(G).c_str(), PRUNE ? "pruned" : "all behaviours", S.PF.size(), hit ? "BROKEN" : "complete", good, bad, ill, in, out, hitset.size()); fflush(stdout); }
}
