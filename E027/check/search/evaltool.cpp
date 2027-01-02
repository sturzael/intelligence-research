// Reads lines "d n <algorithm>" and prints, for each: legal?, can disagree?, can hang? (the list of phases repeats for ever), then every phase's relations in hex.
// With argument `once` the list runs once and is followed by phases that do nothing.
#include "core.hpp"
int main(int c, char** a) { bool once = c > 1 && string(a[1]) == "once";
  string line; map<pair<int, int>, unique_ptr<Size>> S;
  while (getline(cin, line)) { if (line.empty()) continue; istringstream in(line); int d, n; in >> d >> n; auto A = readAlg(in);
    auto& Z = S[{d, n}]; if (!Z) Z = make_unique<Size>(d, n);
    auto v = once ? verdictOnce(*Z, A) : verdict(*Z, A); printf("%d %d %d", (int)legal(d, A), (int)v.first, (int)v.second);
    for (auto& p : A) { Rel R = phaseRel(*Z, p); printf(" |"); for (int s = 0; s <= n; s++) printf(" %llx %x %x", (unsigned long long)R.D[s], R.U[s][0], R.U[s][1]); }
    puts(""); }
}
