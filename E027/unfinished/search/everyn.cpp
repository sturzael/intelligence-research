// All claims against every size at once, in one process (the system for all sizes is built only once). everyn d [simple] [noprune]
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { int d = atoi(v[1]); for (int i = 2; i < c; i++) { if (string(v[i]) == "simple") SIMPLE = true; if (string(v[i]) == "noprune") PRUNE = false; }
  printf("all-sizes system: %s; %s\n", SIMPLE ? "positions only (simple.hpp)" : "exact linear programming (allsizes.hpp)", PRUNE ? "pruned" : "no pruning"); struct T { const char* name; Mode mo; int m; const char* what; } t[] = {
    {"agree", AGREE, d + 1, "claim 1: a size that can disagree is caught at d+1"}, {"cons", CONS, d + 1, "claim 2: a size that can hang is caught at d+1, by a hang or a disagreement"},
    {"consd", CONSD, d + 1, "one size for everything: if d+1 machines never hang and never disagree, no size can disagree"}, {"term", TERM, 2 * d + 1, "termination alone: a size that can hang is caught at 2d+1, by a hang"}, {"agree", AGREE, 2 * d + 1, "agreement alone at 2d+1 (the published bound)"}};
  for (auto& x : t) { int hits = 0, total = 0; u64 ph = 0, st = 0, off = 0; double b = now(); for (auto& G : chains(d)) { Search S(d, x.m, 0, x.mo, G); bool hit = S.run(); total++; hits += hit; ph += S.PF.size(); st += S.states; off += S.stat["phases offered"];
      if (hit) { printf("  possible counterexample (may be an artefact of the all-sizes system), guards {%s}: ALG %d %zu", names(G).c_str(), d, S.found.size()); for (auto& p : S.found) printf(" %s", show(p).c_str()); puts(""); } }
    printf("d=%d, %d machines against every n at once. %s: %s (%d orders of guards, %d with a hit; %llu phases offered, %llu kept, %llu states; %.0fs)\n", d, x.m, x.what, hits ? "HIT" : "nothing found, search complete", total, hits, (unsigned long long)off, (unsigned long long)ph, (unsigned long long)st, now() - b); fflush(stdout); } }
