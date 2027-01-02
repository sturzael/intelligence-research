// How long do stems and paths have to be before nothing new appears? Counts the different behaviours by the smallest number of rounds that gives them (no pruning). lengths mode d m n
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { if (c < 5) return 2; SIMPLE = true; PRUNE = false; Mode mo = modeOf(v[1]); int d = atoi(v[2]), m = atoi(v[3]), n = atoi(v[4]); map<string, map<int, int>> T; int phases = 0;
  for (auto& G : chains(d)) { Search S(d, m, n, mo, G); S.rounds(); S.paths(false, S.A, S.fA); S.paths(true, S.B, S.fB); S.stems(); auto len = [&](const vector<Sig>& Q, int i) { int k = 0; while (i >= 0) { k++; i = Q[i].next; } return k; };
    for (int i : S.fA) T["paths to the input"][len(S.A, i)]++; for (int i : S.fB) T["paths to the decision"][len(S.B, i)]++; for (int i : S.fST) T["stems"][len(S.ST, i)]++; phases++; }
  printf("%s d=%d m=%d n=%d (0 = every size at once), %d orders of guards together:", v[1], d, m, n, phases); for (auto& [k, t] : T) { printf("  %s:", k.c_str()); for (auto& [l, x] : t) printf(" %d with %d round%s,", x, l, l > 1 ? "s" : ""); } puts(""); }
