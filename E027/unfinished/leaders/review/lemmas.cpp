// Tests the one-phase claims of PLAN.md (IN, DEC, BOTH, STAY, Q, Calm, Live) for every phase with at most rmax rounds, small system with named machines.
// lemmas d N n stamped lmax stemmax rmax want seed [r7] [soft] [chain index or -1] [cap]
// "want" = about how many phases to test (0 = all).  slot, "represents", "mostly" exactly as in PLAN.md.
#include "phases.hpp"
static int slotn(int a, int n) { return (d * a + n - 1) / n; }
struct Viol { u64 count = 0; int rounds = 99; string text; };
int main(int c, char** v) {
    d = atoi(v[1]); int N = atoi(v[2]), n = atoi(v[3]); ST = atoi(v[4]); int lmax = atoi(v[5]), sm = atoi(v[6]), rmax = atoi(v[7]); double want = atof(v[8]); rng.seed(atoi(v[9]));
    if (c > 10) R7 = atoi(v[10]); if (c > 11) SOFT = atoi(v[11]); int only = c > 12 ? atoi(v[12]) : -1; if (c > 13) capA = capD = capS = atoi(v[13]);
    bool lead = !(c > 14 && atoi(v[14]) == 0);
    S[0].init(N, true); S[1].init(n, false); Sys &A = S[0], &B = S[1];
    // classes of large states: what counts is only mv
    map<array<int, 2>, int> cid; vector<array<int, 2>> cl; vector<int> cls(B.nS); for (int e = 0; e < B.nS; e++) { auto it = cid.find(B.mv[e]); if (it == cid.end()) { it = cid.emplace(B.mv[e], (int)cl.size()).first; cl.push_back(B.mv[e]); } cls[e] = it->second; }
    int nC = cl.size(), W = A.W0; vector<Bits> rep(nC, Bits(W, 0)); vector<vector<int>> reps(nC); Bits mostly[2] = {Bits(W, 0), Bits(W, 0)};
    for (int k = 0; k < nC; k++) for (int f = 0; f < A.nS; f++) if (A.mv[f][0] >= slotn(cl[k][0], n) && A.mv[f][1] >= slotn(cl[k][1], n)) { setb(&rep[k][0], f); reps[k].push_back(f); }
    for (int k = 0; k < nC; k++) if (reps[k].empty()) { printf("START fails: %d %d has no small representative\n", cl[k][0], cl[k][1]); }
    for (int f = 0; f < A.nS; f++) for (int w = 0; w < 2; w++) if (A.mv[f][w] >= d) setb(&mostly[w][0], f);
    vector<vector<int>> marks(A.nS); for (int m = 0; m < A.nM; m++) marks[A.unm[m]].push_back(m);
    const char* name[] = {"IN", "DEC", "BOTH", "STAY", "Q", "ALL", "CALM", "LIVE", "CALMQ"}; Viol vi[9]; u64 tests[9] = {0}, outs = 0, both = 0; u64 total = 0;
    auto sS = [&](int f) { string r = "levels"; for (size_t i = 0; i < A.keyS[f].size(); i += 2) r += " " + to_string(A.keyS[f][i]) + "x0+" + to_string(A.keyS[f][i + 1]) + "x1"; return r; };
    auto chs = chains(); int ci = -1;
    for (auto& ch : chs) {
        ci++; if (only >= 0 && ci != only) continue;
        CH = ch; makeRounds(lead); makeLines(lmax, sm); makeHeads();
        string cs; for (auto g : CH) cs += ps(g) + " ";
        u64 tot = (u64)(AL.size() + 1) * (DL.size() + 1) * (HD.size() + SL.size()) + (u64)AI.size() * DI.size(); double pr = want > 0 ? want / tot : 1; uniform_real_distribution<double> U(0, 1);
        fprintf(stderr, "chain %s: %zu input lines, %zu decision lines, %zu stems, %zu forks, %zu + %zu lines from the inputs, %.3g phases at most, share tested %.3g\n", cs.c_str(), AL.size(), DL.size(), SL.size(), HD.size(), AI.size(), DI.size(), (double)tot, min(1.0, pr));
        vector<u64> td(nC * NF), tu(nC); vector<Bits> uS(A.nM, Bits(W));
        // note: nC <= 2 n <= 64
        forAll(rmax, [&]() { return pr >= 1 || U(rng) < pr; }, [&](Sig& g, int rounds, const function<string()>& txt) {
            total++;
            fill(td.begin(), td.end(), 0); fill(tu.begin(), tu.end(), 0);
            for (int e = 0; e < B.nS; e++) { for (int f = 0; f < NF; f++) EACHBIT(&g.td[1][((size_t)e * NF + f) * B.W0], B.W0, x) td[cls[e] * NF + f] |= 1ull << cls[x]; EACHBIT(&g.tu[1][(size_t)e * B.W0], B.W0, x) tu[cls[e]] |= 1ull << cls[x]; }
            for (int m = 0; m < A.nM; m++) { fill(uS[m].begin(), uS[m].end(), 0); EACHBIT(&g.tu[0][(size_t)m * A.W1], A.W1, x) setb(&uS[m][0], A.unm[x]); }
            auto T = [&](int e, int f) { return &g.td[0][((size_t)e * NF + f) * W]; };
            auto meets = [&](const u64* a, const u64* b) { for (int i = 0; i < W; i++) if (a[i] & b[i]) return true; return false; };
            auto some = [&](const u64* a) { for (int i = 0; i < W; i++) if (a[i]) return true; return false; };
            bool hit[9] = {false};
            auto fail = [&](int w, int k, int k2, int e, int m, int val) {
                if (!hit[w]) vi[w].count++; hit[w] = true;
                if (rounds < vi[w].rounds) { vi[w].rounds = rounds; char b[400]; snprintf(b, 400, "n=%d large (%d,%d)->(%d,%d) value %d; small from %s, machine 0 %s", n, k >= 0 ? cl[k][0] : -1, k >= 0 ? cl[k][1] : -1, k2 >= 0 ? cl[k2][0] : -1, k2 >= 0 ? cl[k2][1] : -1, val, sS(e).c_str(), m >= 0 ? ("holds " + to_string(A.own[m]) + " at level " + to_string(A.keyM[m][A.keyM[m].size() - 2])).c_str() : "-"); vi[w].text = string(b) + "\n      " + txt(); }
            };
            // per small state: can it go OUT, can it decide both
            vector<char> out(A.nS), bo(A.nS);
            for (int e = 0; e < A.nS; e++) { bo[e] = some(T(e, 3)); out[e] = 0; for (int w = 0; w < 2; w++) if (meets(T(e, 1 + w), &mostly[1 - w][0]) || meets(T(e, 3), &mostly[1 - w][0])) out[e] |= 1 << w; }
            bool liveL = false;
            for (int k = 0; k < nC; k++) {
                u64 any = td[k * NF] | td[k * NF + 1] | td[k * NF + 2] | td[k * NF + 3]; liveL |= (td[k * NF + 1] | td[k * NF + 2] | td[k * NF + 3]) != 0;
                for (int e : reps[k]) {
                    for (u64 b = any; b; b &= b - 1) { int k2 = __builtin_ctzll(b); tests[0]++; bool ok = false; for (int f = 0; f < 4 && !ok; f++) ok = meets(T(e, f), &rep[k2][0]); if (!ok) fail(0, k, k2, e, -1, -1); }
                    for (int w = 0; w < 2; w++) {
                        u64 x = td[k * NF + 1 + w] | td[k * NF + 3];
                        for (u64 b = x; b; b &= b - 1) { int k2 = __builtin_ctzll(b); tests[1]++; bool ok = meets(T(e, 1 + w), &rep[k2][0]) || meets(T(e, 3), &rep[k2][0]); if (!ok && (out[e] >> w & 1)) { ok = true; outs++; } if (!ok) fail(1, k, k2, e, -1, w); }
                        if (x) { tests[5]++; if (!some(T(e, 4 + w))) fail(5, k, -1, e, -1, w); }
                    }
                    if (td[k * NF + 3]) { tests[2]++; if (!bo[e]) fail(2, k, -1, e, -1, -1); }
                    if (tu[k]) {
                        tests[4]++; if (!some(T(e, 0))) fail(4, k, -1, e, -1, -1);
                        for (u64 b = tu[k]; b; b &= b - 1) { int k2 = __builtin_ctzll(b); for (int m : marks[e]) { tests[3]++; bool ok = meets(&uS[m][0], &rep[k2][0]); if (!ok && bo[e]) { ok = true; both++; } if (!ok && out[e]) { ok = true; outs++; } if (!ok) fail(3, k, k2, e, m, -1); } }
                    }
                }
            }
            bool liveS = false; for (int e = 0; e < A.nS; e++) liveS |= some(T(e, 1)) || some(T(e, 2)) || bo[e];
            for (int e = 0; e < A.nS; e++) for (int w = 0; w < 2; w++) if (getb(&mostly[w][0], e)) {
                tests[6]++; if (!meets(T(e, 0), &mostly[w][0]) && !meets(T(e, 1 + w), &mostly[w][0])) fail(6, -1, -1, e, -1, w);
                if (liveL || liveS) { tests[7]++; if (!some(T(e, 4 + w))) fail(7, -1, -1, e, -1, w); }
            }
        });
    }
    printf("d=%d N=%d n=%d %s R7=%d soft=%d lines<=%d stem<=%d rounds<=%d: %llu phases\n", d, N, n, ST ? "timestamps" : "plain", (int)R7, (int)SOFT, lmax, sm, rmax, total);
    for (int w = 0; w < 8; w++) { printf("  %-5s %llu tests, %llu phases fail\n", name[w], tests[w], vi[w].count); if (vi[w].count) printf("    smallest: %d rounds, %s\n", vi[w].rounds, vi[w].text.c_str()); }
    printf("  OUT used %llu times, both values %llu times\n", outs, both);
}
