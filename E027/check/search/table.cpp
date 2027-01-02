// For each number of machines m: does checking exactly m machines catch every fault of every size? table d maxm
// Three questions: agreement alone, termination alone, both together (m solves consensus => every n does).
// '.' = yes, for every n (search against all sizes at once is complete). Otherwise the smallest real size n <= 15 with a fault that m machines do not show.
#define SEARCH_NO_MAIN
#include "search.cpp"
static bool hit(int d, int m, int n, Mode mo, vector<PhaseSpec>* out = nullptr) { for (auto& G : chains(d)) { Search S(d, m, n, mo, G); if (S.run()) { if (out) *out = S.found; return true; } } return false; }
int main(int c, char** v) { int d = atoi(v[1]), M = c > 2 ? atoi(v[2]) : 15; printf("d=%d. Checking exactly m machines: which faults of some other size are missed?\n m   agreement alone     termination alone   both together\n", d);
  for (int m = 1; m <= M; m++) { string cell[3]; vector<string> ex; for (int q = 0; q < 3; q++) { vector<Mode> ms = q == 0 ? vector<Mode>{AGREE} : q == 1 ? vector<Mode>{TERM} : vector<Mode>{CONS, CONSD}; bool h = false; for (auto mo : ms) h |= hit(d, m, 0, mo); if (!h) { cell[q] = "."; continue; }
      int found = 0; vector<PhaseSpec> A; for (int n = 1; n <= 15 && !found; n++) if (n != m) for (auto mo : ms) if (hit(d, m, n, mo, &A)) { found = n; break; }
      cell[q] = found ? "misses n=" + to_string(found) : "unclear"; if (found && m > d) { string s = "     " + string(q == 0 ? "agreement" : q == 1 ? "termination" : "both") + ": ALG " + to_string(d) + " " + to_string(A.size()); for (auto& p : A) s += " " + show(p); ex.push_back(s); } }
    printf("%2d   %-18s  %-18s  %-18s\n", m, cell[0].c_str(), cell[1].c_str(), cell[2].c_str()); for (auto& s : ex) puts(s.c_str()); fflush(stdout); } }
