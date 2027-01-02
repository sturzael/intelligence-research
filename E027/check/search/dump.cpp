// Prints every kept phase of the closed set as explicit rounds (one per line), for an independent re-check in Python. dump mode d m n [prune]
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { if (c < 5) return 2; Mode mo = modeOf(v[1]); int d = atoi(v[2]), m = atoi(v[3]), n = atoi(v[4]); PRUNE = c > 5; int q = 0;
  for (auto& G : chains(d)) { Search S(d, m, n, mo, G); S.run(); q++; printf("ORDER %d %s\n", q, names(G).c_str()); for (int e : S.PF.tag) printf("PHASE %s\n", show(S.spec(S.P[e])).c_str()); } }
