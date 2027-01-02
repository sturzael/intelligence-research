// Searches ALL lists of phases, of any length, over the phases of a given shape, for a list with which N machines solve consensus and n machines do not (led_cutoff), and for one with
// which n machines can disagree and N cannot (led_agreement_cutoff).
// words d N n stamped lmax stemmax rmax want seed r7 soft chain cap lead maxstates
// A word state holds, for both systems: every (inputs, decisions so far) that can be reached without two decisions, and every (inputs, watched machine) with that machine undecided.
// A word state that is worse in all respects than an older one (N can do more, n can do less) is dropped, and so are such phases. This keeps every counterexample.
// Stamped: inputs of the large system are only kept up to (m0, m1), joined over all inputs with these numbers. So n may seem able to do more than it is: no counterexample is lost, but each hit is replayed exactly.
#include "phases.hpp"
struct Part { int K, WK, M, WM; vector<int> start, startM; };            // K input states, M watched states
struct WS { vector<u64> s, l; string txt; int rounds; };
int main(int c, char** v) {
    d = atoi(v[1]); int N = atoi(v[2]), n = atoi(v[3]); ST = atoi(v[4]); int lmax = atoi(v[5]), sm = atoi(v[6]), rmax = atoi(v[7]); double want = atof(v[8]); rng.seed(atoi(v[9]));
    R7 = atoi(v[10]); SOFT = atoi(v[11]); int only = atoi(v[12]); capA = capD = capS = atoi(v[13]); bool lead = atoi(v[14]); size_t maxst = atol(v[15]); if (c > 16) R6 = atoi(v[16]);
    bool fullL = !ST; S[0].init(N, true); S[1].init(n, fullL); Sys &A = S[0], &B = S[1];
    map<array<int, 2>, int> cid; vector<int> cls(B.nS); int nC = 0; for (int e = 0; e < B.nS; e++) { auto it = cid.find(B.mv[e]); if (it == cid.end()) it = cid.emplace(B.mv[e], nC++).first; cls[e] = it->second; }
    Part P[2]; P[0] = {A.nS, A.W0, A.nM, A.W1, {}, {}}; if (fullL) P[1] = {B.nS, B.W0, B.nM, B.W1, {}, {}}; else P[1] = {nC, 1, nC, 1, {}, {}};
    auto oneLevel = [](const Sys& s, int e) { return s.keyS[e].size() == 2; };
    for (int e = 0; e < A.nS; e++) if (oneLevel(A, e)) P[0].start.push_back(e); for (int m = 0; m < A.nM; m++) if (oneLevel(A, A.unm[m])) P[0].startM.push_back(m);
    if (fullL) { for (int e = 0; e < B.nS; e++) P[1].start.push_back(e); for (int m = 0; m < B.nM; m++) P[1].startM.push_back(m); }
    else { set<int> q; for (int e = 0; e < B.nS; e++) if (oneLevel(B, e)) q.insert(cls[e]); P[1].start.assign(q.begin(), q.end()); P[1].startM = P[1].start; }
    auto chs = chains(); int ci = -1; bool anyHit = false;
    for (auto& ch : chs) {
        ci++; if (only >= 0 && ci != only) continue;
        CH = ch; makeRounds(lead); makeLines(lmax, sm); makeHeads(); string cs; for (auto g : CH) cs += ps(g) + " ";
        u64 tot = (u64)(AL.size() + 1) * (DL.size() + 1) * (HD.size() + SL.size()) + (u64)AI.size() * DI.size(); double pr = want > 0 ? want / tot : 1; uniform_real_distribution<double> U(0, 1);
        vector<WS> al; unordered_set<u64> seen; u64 raw = 0;
        forAll(rmax, [&]() { return pr >= 1 || U(rng) < pr; }, [&](Sig& g, int rounds, const function<string()>& txt) {
            raw++; WS w; w.rounds = rounds;
            for (int e = 0; e < A.nS; e++) for (int f = 0; f < 4; f++) { const u64* p = &g.td[0][((size_t)e * NF + f) * A.W0]; w.s.insert(w.s.end(), p, p + A.W0); } w.s.insert(w.s.end(), g.tu[0].begin(), g.tu[0].end());
            if (fullL) { for (int e = 0; e < B.nS; e++) for (int f = 0; f < 4; f++) { const u64* p = &g.td[1][((size_t)e * NF + f) * B.W0]; w.l.insert(w.l.end(), p, p + B.W0); } w.l.insert(w.l.end(), g.tu[1].begin(), g.tu[1].end()); }
            else { w.l.assign(nC * 5, 0); for (int e = 0; e < B.nS; e++) { for (int f = 0; f < 4; f++) EACHBIT(&g.td[1][((size_t)e * NF + f) * B.W0], B.W0, x) w.l[cls[e] * 4 + f] |= 1ull << cls[x]; EACHBIT(&g.tu[1][(size_t)e * B.W0], B.W0, x) w.l[nC * 4 + cls[e]] |= 1ull << cls[x]; } }
            if (!seen.insert(hv(hv(1, w.s), w.l)).second) return;
            w.txt = txt(); al.push_back(move(w));
        });
        sort(al.begin(), al.end(), [](const WS& a, const WS& b) { return a.rounds < b.rounds; });
        size_t dist = al.size();
        auto sub = [](const vector<u64>& a, const vector<u64>& b) { for (size_t i = 0; i < a.size(); i++) if (a[i] & ~b[i]) return false; return true; };
        if (al.size() < 60000) { vector<char> dead(al.size(), 0); for (size_t i = 0; i < al.size(); i++) if (!dead[i]) for (size_t j = 0; j < al.size(); j++) if (i != j && !dead[j] && sub(al[i].s, al[j].s) && sub(al[j].l, al[i].l)) dead[j] = 1; vector<WS> k; for (size_t i = 0; i < al.size(); i++) if (!dead[i]) k.push_back(move(al[i])); al = move(k); }
        // word states: [s: ag (3 K W), un (WM)] [l: same] [flag: the large system has disagreed]
        int ls = 3 * P[0].WK + P[0].WM, ll = 3 * P[1].WK + P[1].WM;
        struct St { vector<u64> s, l; bool D; int from, by, len; }; vector<St> st; unordered_set<u64> sh; size_t at = 0; bool hitA = false, hitC = false, full = true;
        auto step = [&](int q, const vector<u64>& x, const vector<u64>& sig, vector<u64>& y) {
            Part& p = P[q]; y.assign(q ? ll : ls, 0); bool D = false;
            for (int fl = 0; fl < 3; fl++) EACHBIT(&x[fl * p.WK], p.WK, e) for (int f = 0; f < 4; f++) { const u64* t = &sig[((size_t)e * 4 + f) * p.WK]; int nf = fl | f; if (nf == 3) { for (int i = 0; i < p.WK; i++) D |= t[i] != 0; } else for (int i = 0; i < p.WK; i++) y[nf * p.WK + i] |= t[i]; }
            const u64* tu = &sig[(size_t)p.K * 4 * p.WK]; EACHBIT(&x[3 * p.WK], p.WM, m) for (int i = 0; i < p.WM; i++) y[3 * p.WK + i] |= tu[(size_t)m * p.WM + i];
            return D;
        };
        { St z; z.D = false; z.from = z.by = -1; z.len = 0; z.s.assign(ls, 0); z.l.assign(ll, 0); for (int e : P[0].start) setb(&z.s[0], e); for (int m : P[0].startM) setb(&z.s[3 * P[0].WK], m); for (int e : P[1].start) setb(&z.l[0], e); for (int m : P[1].startM) setb(&z.l[3 * P[1].WK], m); st.push_back(z); }
        auto show = [&](const char* what, int i, int by) { vector<int> w = {by}; for (; i > 0; i = st[i].from) w.push_back(st[i].by); printf("  %s d=%d N=%d n=%d %s R7=%d soft=%d chain %s\n    [", what, d, N, n, ST ? "timestamps" : "plain", (int)R7, (int)SOFT, cs.c_str()); for (int j = (int)w.size() - 1; j >= 0; j--) printf("%s%s", al[w[j]].txt.c_str(), j ? ",\n     " : "]\n"); };
        for (; at < st.size() && !(hitA && hitC); at++) {
            if (st.size() > maxst) { full = false; break; }
            for (int a = 0; a < (int)al.size() && !(hitA && hitC); a++) {
                St z; if (step(0, st[at].s, al[a].s, z.s)) continue;          // N machines can disagree: nothing to find any more
                z.D = step(1, st[at].l, al[a].l, z.l) || st[at].D; if (z.D) z.l.assign(ll, ~0ull);
                z.from = at; z.by = a; z.len = st[at].len + 1;
                bool us = false, ul = z.D; for (int i = 0; i < P[0].WM; i++) us |= z.s[3 * P[0].WK + i] != 0; for (int i = 0; i < P[1].WM; i++) ul |= z.l[3 * P[1].WK + i] != 0;
                if (z.D && !hitA) { hitA = true; show("DISAGREE: n can, N cannot", at, a); }
                if (!us && ul && !hitC) { hitC = true; show("SOLVES: N does, n does not", at, a); }
                if (!sh.insert(hv(hv(z.D, z.s), z.l)).second) continue;
                bool dom = false; size_t lim = min(st.size(), (size_t)3000); for (size_t i = 0; i < lim && !dom; i++) dom = sub(st[i].s, z.s) && sub(z.l, st[i].l); if (dom) continue;
                st.push_back(move(z));
            }
        }
        int longest = 0; for (auto& x : st) longest = max(longest, x.len);
        printf("d=%d N=%d n=%d %s R7=%d soft=%d lead=%d chain %s: %llu phases (lines<=%d stem<=%d rounds<=%d%s), %zu different, %zu not beaten, %zu word states%s, longest %d: %s\n", d, N, n, ST ? "timestamps" : "plain", (int)R7, (int)SOFT, (int)lead, cs.c_str(), raw, lmax, sm, rmax, pr < 1 ? ", sample" : ", all", dist, al.size(), st.size(), full ? "" : " (stopped)", longest, hitA || hitC ? "COUNTEREXAMPLE" : "none"); fflush(stdout);
        anyHit |= hitA || hitC;
    }
    return anyHit ? 3 : 0;
}
