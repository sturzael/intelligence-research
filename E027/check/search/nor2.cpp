// What if rule R2 (all guards in one order of strictness) is dropped? Same searches with every legal guard allowed in one algorithm. nor2 d [simple]
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { int d = atoi(v[1]); SIMPLE = c > 2; vector<Guard> G; for (int k = 0; k < d; k++) for (int p = 0; p < 4; p++) if (fits(d, true, {-1, 0}, {k, p})) G.push_back({k, p});
  printf("d=%d, all guards together {%s}\n", d, names(G).c_str());
  struct T { const char* name; Mode mo; int m; } t[] = {{"agreement alone", AGREE, d + 1}, {"consensus (hang)", CONS, d + 1}, {"consensus (disagree)", CONSD, d + 1}, {"termination alone", TERM, 2 * d + 1}, {"agreement alone", AGREE, 2 * d + 1}, {"consensus (hang)", CONS, 2 * d + 1}};
  for (auto& x : t) { Search S(d, x.m, 0, x.mo, G); bool h = S.run(); printf("  %s, m=%d against every n at once: %s (phases %zu, states %llu)\n", x.name, x.m, h ? "HIT" : "nothing found, search complete", S.PF.size(), (unsigned long long)S.states); fflush(stdout);
    if (h) for (int n = 1; n <= 15; n++) if (n != x.m) { Search R(d, x.m, n, x.mo, G); if (R.run()) { printf("    real: n=%d shows it, m=%d does not. ALG %d %zu", n, x.m, d, R.found.size()); for (auto& p : R.found) printf(" %s", show(p).c_str()); printf("  (legal with R2: %d)\n", (int)legal(d, R.found)); break; } } } }
