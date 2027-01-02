// prints the effect of random phases, for comparison with lit.py. dump d n0 n1 stamped lmax stemmax rmax count seed
#include "phases.hpp"
int main(int c, char** v) {
    d = atoi(v[1]); int n0 = atoi(v[2]), n1 = atoi(v[3]); ST = atoi(v[4]); int lmax = atoi(v[5]), sm = atoi(v[6]), rmax = atoi(v[7]); double want = atof(v[8]); rng.seed(atoi(v[9]));
    if (c > 10) R7 = atoi(v[10]);
    S[0].init(n0, true); S[1].init(n1, true); capA = capD = capS = 60;
    for (auto& ch : chains()) {
        CH = ch; makeRounds(true); makeLines(lmax, sm); makeHeads();
        fprintf(stderr, "chain of %zu guards: %zu input lines, %zu decision lines, %zu stems, %zu heads, %zu + %zu from the inputs\n", CH.size(), AL.size(), DL.size(), SL.size(), HD.size(), AI.size(), DI.size());
        u64 tot = (AL.size() + 1) * (DL.size() + 1) * (HD.size() + SL.size()) + AI.size() * DI.size(); double pr = want / tot; uniform_real_distribution<double> U(0, 1);
        forAll(rmax, [&]() { return U(rng) < pr; }, [&](Sig& g, int, const function<string()>& txt) {
            for (int q = 0; q < 2; q++) {
                Sys& s = S[q]; printf("%d\t%d\t%d\t%s\t[", d, s.n, (int)ST, txt().c_str());
                auto ks = [](const vector<int>& k) { string r = "("; for (int x : k) r += to_string(x) + ","; return r + ")"; };
                for (int a = 0; a < s.nS; a++) for (int f = 0; f < NF; f++) EACHBIT(&g.td[q][((size_t)a * NF + f) * s.W0], s.W0, b) printf("(%s,%d,%s),", ks(s.keyS[a]).c_str(), f, ks(s.keyS[b]).c_str());
                printf("]\t[");
                for (int a = 0; a < s.nM; a++) EACHBIT(&g.tu[q][(size_t)a * s.W1], s.W1, b) printf("(%s,%s),", ks(s.keyM[a]).c_str(), ks(s.keyM[b]).c_str());
                printf("]\n");
            }
        });
    }
}
