// Side question: which of the paper's rules does the cutoff need? The same searches with some rules dropped. rules d mask [simple]
// mask: 1 = min and most allowed on every field (no R3), 2 = a share of 0 allowed with every predicate (no R4), 4 = a guard's share need not match the network's promise, 8 = no common order of strictness (no R2)
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { int d = atoi(v[1]), mask = atoi(v[2]); SIMPLE = c > 3; dropped() = mask & 7;
  vector<vector<Guard>> orders; if (mask & 8) { vector<Guard> G; for (int k = 0; k < d; k++) for (int p = 0; p < 4; p++) if (fits(d, true, {-1, 0}, {k, p})) G.push_back({k, p}); orders = {G}; } else orders = chains(d);
  printf("d=%d, dropped:%s%s%s%s%s\n", d, mask & 8 ? " R2" : "", mask & 1 ? " R3" : "", mask & 2 ? " R4" : "", mask & 4 ? " network-rule" : "", mask ? "" : " nothing");
  struct T { const char* name; Mode mo; int m; } t[] = {{"agreement alone      ", AGREE, d + 1}, {"consensus, n hangs   ", CONS, d + 1}, {"consensus, n disagrees", CONSD, d + 1}, {"termination alone    ", TERM, 2 * d + 1}, {"agreement alone      ", AGREE, 2 * d + 1}};
  for (auto& x : t) { bool h = false; for (auto& G : orders) { Search S(d, x.m, 0, x.mo, G); if (S.run()) { h = true; break; } } printf("  %s m=%d against every n: %s", x.name, x.m, h ? "HIT" : "nothing found, search complete\n"); fflush(stdout);
    if (h) { bool real = false; for (int n = 1; n <= 12 && !real; n++) if (n != x.m) for (auto& G : orders) { Search R(d, x.m, n, x.mo, G); if (R.run()) { real = true; printf(" and a real one: n=%d shows the fault, m=%d does not.\n    ALG %d %zu", n, x.m, d, R.found.size()); for (auto& p : R.found) printf(" %s", show(p).c_str()); puts(""); break; } }
      if (!real) puts(", but no real size up to 12 shows it"); } fflush(stdout); } }
