// Every phase of the language up to a given number of rounds, with its effect for both systems. Phases with the same effect are listed once.
#include "named.hpp"

struct ALine { vector<u64> tab[2]; Ln rs; bool cast, pos; };              // ephemeral field y -> set of fields that can be written as inputs
struct DLine { vector<u16> info[2]; Ln rs; bool cast, pos; };             // ephemeral field z -> what can be decided
struct Stem { vector<u64> tab[2]; Ln rs; bool conv; };                    // source -> set of fields x
struct AIn { vector<u64> tab[2]; Ln rs; };                                // the same from the inputs, for `apart` at the start
struct DIn { vector<u16> info[2]; Ln rs; };
struct Head { vector<int> es[2]; const Stem* stem; Jnt j; int kind; int len; bool conv; };    // kind 0: fork. es = interned set of menu pairs for each source

static vector<Guard> CH;                                                  // the guards in use
static vector<Rnd> RE, RI; static vector<Jnt> JE, JI;
static vector<vector<vector<int>>> eE[2], eI[2];                          // [system][round][x] -> list of ml * 8 + mo
static vector<vector<vector<pair<int, int>>>> jE[2], jI[2];
static vector<ALine> AL; static vector<DLine> DL; static vector<Stem> SL; static vector<AIn> AI; static vector<DIn> DI; static vector<Head> HD;
static vector<vector<pair<int, int>>> ES[2]; static map<vector<pair<int, int>>, int> esid[2];

static u64 mix(u64 h, u64 x) { h ^= x + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdull; return h ^ (h >> 32); }
template <class V> static u64 hv(u64 h, const V& v) { for (auto x : v) h = mix(h, (u64)x); return h; }

static void makeRounds(bool lead) {
    RE.clear(); RI.clear(); JE.clear(); JI.clear();
    for (auto k : allLinks(lead)) for (auto g : CH) {
        if (linkFits(false, k, g)) RE.push_back({k, g}); if (linkFits(true, k, g)) RI.push_back({k, g});
        for (auto h : CH) { if (linkFits(false, k, g) && linkFits(false, k, h)) JE.push_back({k, g, h}); if (linkFits(true, k, g) && linkFits(true, k, h)) JI.push_back({k, g, h}); }
    }
    for (int q = 0; q < 2; q++) {
        auto one = [&](bool inp, const Rnd& r, int x) { vector<int> v; for (auto& e : S[q].entries(inp, x, r.k, r.g, nullptr)) v.push_back(Sys::yOf(e.first) * 8 + Sys::yOf(e.second)); return v; };
        eE[q].clear(); eI[q].clear(); jE[q].clear(); jI[q].clear();
        for (auto& r : RE) { eE[q].emplace_back(); for (int x = 0; x < S[q].T; x++) eE[q].back().push_back(one(false, r, x)); }
        for (auto& r : RI) { eI[q].emplace_back(); for (int s = 0; s < (int)S[q].src.size(); s++) eI[q].back().push_back(one(true, r, s)); }
        for (auto& j : JE) { jE[q].emplace_back(); for (int x = 0; x < S[q].T; x++) jE[q].back().push_back(S[q].entries(false, x, j.k, j.g, &j.h)); }
        for (auto& j : JI) { jI[q].emplace_back(); for (int s = 0; s < (int)S[q].src.size(); s++) jI[q].back().push_back(S[q].entries(true, s, j.k, j.g, &j.h)); }
    }
}
// effect of "a round, then the rest", where the rest is given for every field
static vector<u64> preA(int q, const vector<vector<int>>& ent, const vector<u64>& rest) {
    Sys& s = S[q]; vector<Bits> memo(64); vector<u64> r(ent.size() * s.WT, 0);
    for (size_t x = 0; x < ent.size(); x++) for (int e : ent[x]) {
        if (memo[e].empty()) { memo[e].assign(s.WT, 0); EACHBIT(s.prod[e], s.WT, z) for (int i = 0; i < s.WT; i++) memo[e][i] |= rest[(size_t)z * s.WT + i]; }
        for (int i = 0; i < s.WT; i++) r[x * s.WT + i] |= memo[e][i];
    }
    return r;
}
static vector<u16> preD(int q, const vector<vector<int>>& ent, const vector<u16>& rest) {
    Sys& s = S[q]; vector<int> memo(64, -1); vector<u16> r(ent.size(), 0);
    for (size_t x = 0; x < ent.size(); x++) for (int e : ent[x]) {
        if (memo[e] < 0) { memo[e] = 0; EACHBIT(s.prod[e], s.WT, z) memo[e] |= rest[z]; }
        r[x] |= memo[e];
    }
    return r;
}
static vector<u64> identity(int q) { Sys& s = S[q]; vector<u64> r((size_t)s.T * s.WT, 0); for (int x = 0; x < s.T; x++) setb(&r[(size_t)x * s.WT], x); return r; }

static mt19937_64 rng(1);
static size_t capA = 1000000, capD = 1000000, capS = 1000000;             // at most so many of each length are extended or kept (random choice), for sampling
template <class V> static void thin(vector<V>& v, size_t cap) { if (v.size() <= cap) return; shuffle(v.begin(), v.end(), rng); v.resize(cap); }

static void makeLines(int lmax, int stemMax) {
    AL.clear(); DL.clear(); SL.clear(); AI.clear(); DI.clear();
    vector<u64> id[2] = {identity(0), identity(1)}; vector<u16> ci[2] = {S[0].cinfo, S[1].cinfo};
    set<u64> sa, sd, ss, ta, td;
    vector<ALine> pa; vector<DLine> pd;
    for (int len = 1; len <= lmax; len++) {
        vector<ALine> na; vector<DLine> nd;
        for (size_t r = 0; r < RE.size(); r++) {
            bool conv = RE[r].k.way == 2, cast = RE[r].k.way == 1, pos = need(RE[r].g) > 0;
            if (len == 1) {
                if (conv && R6) continue;
                ALine a; a.rs = {RE[r]}; a.cast = cast; a.pos = pos; DLine c; c.rs = {RE[r]}; c.cast = cast; c.pos = pos;
                for (int q = 0; q < 2; q++) { a.tab[q] = preA(q, eE[q][r], id[q]); c.info[q] = preD(q, eE[q][r], ci[q]); }
                u64 f = (R7 && cast ? 1 : 0) | (SOFT && pos ? 2 : 0);
                if (sa.insert(hv(hv(mix(7, f), a.tab[0]), a.tab[1])).second) na.push_back(a);
                if (sd.insert(hv(hv(mix(7, f), c.info[0]), c.info[1])).second) nd.push_back(c);
                continue;
            }
            u64 f = (R7 && cast ? 1 : 0) | (SOFT && pos ? 2 : 0);
            for (auto& o : pa) { if (SOFT && conv && o.pos) continue; ALine a; for (int q = 0; q < 2; q++) a.tab[q] = preA(q, eE[q][r], o.tab[q]); if (!sa.insert(hv(hv(mix(7, f), a.tab[0]), a.tab[1])).second) continue; a.rs = {RE[r]}; a.rs.insert(a.rs.end(), o.rs.begin(), o.rs.end()); a.cast = cast; a.pos = pos; na.push_back(move(a)); }
            for (auto& o : pd) { if (SOFT && conv && o.pos) continue; DLine a; for (int q = 0; q < 2; q++) a.info[q] = preD(q, eE[q][r], o.info[q]); if (!sd.insert(hv(hv(mix(7, f), a.info[0]), a.info[1])).second) continue; a.rs = {RE[r]}; a.rs.insert(a.rs.end(), o.rs.begin(), o.rs.end()); a.cast = cast; a.pos = pos; nd.push_back(move(a)); }
        }
        thin(na, capA); thin(nd, capD);
        // lines that start from the inputs (for `apart` at the start of a phase)
        for (size_t r = 0; r < RI.size(); r++) {
            bool conv = RI[r].k.way == 2;
            if (len == 1) {
                if (conv && R6) continue;
                AIn a; a.rs = {RI[r]}; DIn c; c.rs = {RI[r]}; for (int q = 0; q < 2; q++) { a.tab[q] = preA(q, eI[q][r], id[q]); c.info[q] = preD(q, eI[q][r], ci[q]); }
                if (ta.insert(hv(hv(3, a.tab[0]), a.tab[1])).second) AI.push_back(a); if (td.insert(hv(hv(3, c.info[0]), c.info[1])).second) DI.push_back(c);
            } else {
                for (auto& o : pa) { if (SOFT && conv && o.pos) continue; AIn a; for (int q = 0; q < 2; q++) a.tab[q] = preA(q, eI[q][r], o.tab[q]); if (!ta.insert(hv(hv(3, a.tab[0]), a.tab[1])).second) continue; a.rs = {RI[r]}; a.rs.insert(a.rs.end(), o.rs.begin(), o.rs.end()); AI.push_back(move(a)); }
                for (auto& o : pd) { if (SOFT && conv && o.pos) continue; DIn a; for (int q = 0; q < 2; q++) a.info[q] = preD(q, eI[q][r], o.info[q]); if (!td.insert(hv(hv(3, a.info[0]), a.info[1])).second) continue; a.rs = {RI[r]}; a.rs.insert(a.rs.end(), o.rs.begin(), o.rs.end()); DI.push_back(move(a)); }
            }
        }
        for (auto& x : na) AL.push_back(x); for (auto& x : nd) DL.push_back(x);
        pa = move(na); pd = move(nd);
    }
    // stems
    vector<Stem> ps_;
    for (int len = 1; len <= stemMax; len++) {
        vector<Stem> ns;
        if (len == 1) for (size_t r = 0; r < RI.size(); r++) { Stem a; for (int q = 0; q < 2; q++) a.tab[q] = preA(q, eI[q][r], id[q]); a.conv = RI[r].k.way == 2; if (ss.insert(hv(hv(SOFT && a.conv ? 5 : 3, a.tab[0]), a.tab[1])).second) { a.rs = {RI[r]}; ns.push_back(a); } }
        else for (size_t r = 0; r < RE.size(); r++) {
            vector<u64> t[2]; for (int q = 0; q < 2; q++) t[q] = preA(q, eE[q][r], id[q]);
            for (auto& o : ps_) {
                if (SOFT && o.conv && need(RE[r].g) > 0) continue;
                Stem a; a.conv = RE[r].k.way == 2;
                for (int q = 0; q < 2; q++) { int W = S[q].WT; size_t ns_ = S[q].src.size(); a.tab[q].assign(ns_ * W, 0); for (size_t s = 0; s < ns_; s++) EACHBIT(&o.tab[q][s * W], W, x) for (int i = 0; i < W; i++) a.tab[q][s * W + i] |= t[q][(size_t)x * W + i]; }
                if (!ss.insert(hv(hv(SOFT && a.conv ? 5 : 3, a.tab[0]), a.tab[1])).second) continue;
                a.rs = o.rs; a.rs.push_back(RE[r]); ns.push_back(move(a));
            }
        }
        thin(ns, capS); for (auto& x : ns) SL.push_back(x); ps_ = move(ns);
    }
}
static int intern(int q, vector<pair<int, int>> v) {
    sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
    vector<pair<int, int>> w; for (auto& e : v) { bool sub = false; for (auto& f : v) if (f != e && (e.first & ~f.first) == 0 && (e.second & ~f.second) == 0) sub = true; if (!sub) w.push_back(e); }
    auto it = esid[q].find(w); if (it != esid[q].end()) return it->second; ES[q].push_back(w); return esid[q][w] = ES[q].size() - 1;
}
static void makeHeads() {
    HD.clear(); set<u64> seen; for (int q = 0; q < 2; q++) { ES[q].clear(); esid[q].clear(); }
    for (size_t j = 0; j < JI.size(); j++) {
        Head h; h.kind = 0; h.stem = nullptr; h.j = JI[j]; h.len = 1; h.conv = JI[j].k.way == 2;
        for (int q = 0; q < 2; q++) for (size_t s = 0; s < S[q].src.size(); s++) h.es[q].push_back(intern(q, jI[q][j][s]));
        if (seen.insert(hv(hv(h.conv ? 11 : 13, h.es[0]), h.es[1])).second) HD.push_back(h);
    }
    // for every field x and joint round: which set of menu pairs (numbered), so that equal ones are joined once
    vector<vector<int>> xid[2]; for (int q = 0; q < 2; q++) for (size_t j = 0; j < JE.size(); j++) { xid[q].emplace_back(); for (int x = 0; x < S[q].T; x++) xid[q].back().push_back(intern(q, jE[q][j][x])); }
    for (auto& st : SL) {
        vector<int> row[2]; vector<vector<u64>> rows[2];                  // sources with the same set of fields x are treated together
        for (int q = 0; q < 2; q++) { map<vector<u64>, int> m; for (size_t s = 0; s < S[q].src.size(); s++) { vector<u64> r(&st.tab[q][s * S[q].WT], &st.tab[q][s * S[q].WT] + S[q].WT); auto it = m.find(r); if (it == m.end()) { it = m.emplace(r, (int)rows[q].size()).first; rows[q].push_back(r); } row[q].push_back(it->second); } }
        for (size_t j = 0; j < JE.size(); j++) {
            if (SOFT && st.conv && (need(JE[j].g) > 0 || need(JE[j].h) > 0)) continue;
            Head h; h.kind = 0; h.stem = &st; h.j = JE[j]; h.len = 1 + st.rs.size(); h.conv = JE[j].k.way == 2;
            for (int q = 0; q < 2; q++) {
                vector<int> id; for (auto& r : rows[q]) { set<int> ids; EACHBIT(r, S[q].WT, x) ids.insert(xid[q][j][x]); vector<pair<int, int>> v; for (int i : ids) v.insert(v.end(), ES[q][i].begin(), ES[q][i].end()); id.push_back(intern(q, v)); }
                for (int r : row[q]) h.es[q].push_back(id[r]);
            }
            if (seen.insert(hv(hv(h.conv ? 11 : 13, h.es[0]), h.es[1])).second) HD.push_back(h);
        }
    }
}
// info of a decision line pulled back through a menu pair: for each y, everything that can be decided if the fork gives y
static vector<u16> pull(int q, pair<int, int> e, const vector<u16>& info) {
    Sys& s = S[q]; vector<u16> w = info, v(s.T); int pw = 1;
    for (int p = 0; p < s.n; p++) {
        int m = p ? e.second : e.first; fill(v.begin(), v.end(), 0);
        for (int c = 0; c < s.T; c++) { int a = c / pw % 3; u16 r = 0; for (int b = 0; b < 3; b++) if (m >> (3 * a + b) & 1) r |= w[c + (b - a) * pw]; v[c] = r; }
        swap(w, v); pw *= 3;
    }
    return w;
}

// The effect of a phase. td[k]: state x flag(0..5) -> states reached, where the flags are those of cinfo. tu[k]: marked state -> marked states reached while the marked machine
// decides nothing (or, if the system is not `full`, state -> states reached while somebody decides nothing).
struct Sig { vector<u64> td[2], tu[2]; };
static const int NF = 6;
struct Reach { int nsrc, T, W0, W1, n; vector<u64> r0, rp; };             // for one input line: source, y -> new states; source, y, p -> new marked states
static void reach(int q, const vector<u64>& tab, Reach& R) {
    Sys& s = S[q]; R.nsrc = s.src.size(); R.T = s.T; R.W0 = s.W0; R.W1 = s.W1; R.n = s.n; R.r0.assign((size_t)R.nsrc * s.T * s.W0, 0); if (s.full) R.rp.assign((size_t)R.nsrc * s.T * s.n * s.W1, 0);
    for (int a = 0; a < R.nsrc; a++) for (int y = 0; y < s.T; y++) {
        u64* o = &R.r0[((size_t)a * s.T + y) * s.W0]; u64* op = s.full ? &R.rp[((size_t)a * s.T + y) * s.n * s.W1] : nullptr;
        EACHBIT(&tab[(size_t)y * s.WT], s.WT, i) { setb(o, s.NC[(size_t)a * s.T + i]); if (op) for (int p = 0; p < s.n; p++) setb(op + p * s.W1, s.NCM[((size_t)a * s.T + i) * s.n + p]); }
    }
}
static void sigInit(Sig& g) { for (int q = 0; q < 2; q++) { Sys& s = S[q]; g.td[q].assign((size_t)s.nS * NF * s.W0, 0); g.tu[q].assign(s.full ? (size_t)s.nM * s.W1 : (size_t)s.nS * s.W0, 0); } }
static inline void addTo(Sig& g, int q, int a, int m, const u64* r0, const u64* rp) {
    Sys& s = S[q]; int st = s.sst[a];
    for (int f = 0; f < NF; f++) if (m >> f & 1) { u64* o = &g.td[q][((size_t)st * NF + f) * s.W0]; for (int i = 0; i < s.W0; i++) o[i] |= r0[i]; }
    if (s.full) { for (int p = 0; p < s.n; p++) if (m >> (UP + p) & 1) { u64* o = &g.tu[q][(size_t)s.smk[a][p] * s.W1]; for (int i = 0; i < s.W1; i++) o[i] |= rp[p * s.W1 + i]; } }
    else if (m >> UP) { u64* o = &g.tu[q][(size_t)st * s.W0]; for (int i = 0; i < s.W0; i++) o[i] |= r0[i]; }
}
// fork: masks per (entry set) are given by `mask`
static void evalFork(Sig& g, int q, const Head& h, const Reach& R, const function<const u16*(int)>& mask) {
    Sys& s = S[q];
    for (int a = 0; a < R.nsrc; a++) { const u16* m = mask(h.es[q][a]); for (int y = 0; y < s.T; y++) if (m[y]) addTo(g, q, a, m[y], &R.r0[((size_t)a * s.T + y) * s.W0], s.full ? &R.rp[((size_t)a * s.T + y) * s.n * s.W1] : nullptr); }
}
static void evalStemApart(Sig& g, int q, const Stem& st, const Reach& R, const vector<u16>& info) {
    Sys& s = S[q];
    for (int a = 0; a < R.nsrc; a++) EACHBIT(&st.tab[q][(size_t)a * s.WT], s.WT, x) addTo(g, q, a, info[x], &R.r0[((size_t)a * s.T + x) * s.W0], s.full ? &R.rp[((size_t)a * s.T + x) * s.n * s.W1] : nullptr);
}
static void evalApart(Sig& g, int q, const vector<u64>& tab, const vector<u16>& info) {
    Sys& s = S[q]; vector<u64> r0(s.W0), rp(s.n * s.W1);
    for (int a = 0; a < (int)s.src.size(); a++) {
        fill(r0.begin(), r0.end(), 0); fill(rp.begin(), rp.end(), 0);
        EACHBIT(&tab[(size_t)a * s.WT], s.WT, i) { setb(&r0[0], s.NC[(size_t)a * s.T + i]); if (s.full) for (int p = 0; p < s.n; p++) setb(&rp[p * s.W1], s.NCM[((size_t)a * s.T + i) * s.n + p]); }
        addTo(g, q, a, info[a], &r0[0], &rp[0]);
    }
}
static string py(const Ln& stem, const string& mid, const string& a, const string& b) { return "(" + ps(stem) + "," + mid + "," + a + "," + b + ")"; }
static string forkS(const Jnt& j) { return "('fork'," + ps(j.k) + "," + ps(j.g) + "," + ps(j.h) + ")"; }

// Calls f(effect, number of rounds, text) for every phase with at most `rmax` rounds. `keep` may skip (sampling).
static u64 nPhases = 0;
static void forAll(int rmax, const function<bool()>& keep, const function<void(Sig&, int, const function<string()>&)>& f) {
    Sig g; vector<u64> id[2] = {identity(0), identity(1)}; vector<u64> none[2], noneIn[2]; vector<u16> dnone[2], dnoneIn[2];
    for (int q = 0; q < 2; q++) {
        Sys& s = S[q]; none[q].assign((size_t)s.T * s.WT, 0); for (int x = 0; x < s.T; x++) setb(&none[q][(size_t)x * s.WT], s.T - 1); noneIn[q].assign(s.src.size() * s.WT, 0); for (size_t x = 0; x < s.src.size(); x++) setb(&noneIn[q][x * s.WT], s.T - 1);
        dnone[q].assign(s.T, s.cinfo[s.T - 1]); dnoneIn[q].assign(s.src.size(), s.cinfo[s.T - 1]);
    }
    // masks: cache[B][q][entry set], B = 0 means the fork decides itself. Filled when first needed.
    vector<array<vector<vector<u16>>, 2>> cache(DL.size() + 1); map<pair<int, int>, vector<u16>> pc;
    for (auto& c : cache) for (int q = 0; q < 2; q++) c[q].resize(ES[q].size());
    auto info = [&](int b, int q) -> const vector<u16>& { return b ? DL[b - 1].info[q] : S[q].cinfo; };
    auto maskOf = [&](int b, int q, int e) -> const u16* { auto& v = cache[b][q][e]; if (v.empty()) { v.assign(S[q].T, 0); for (auto& en : ES[q][e]) { auto w = pull(q, en, info(b, q)); for (int i = 0; i < S[q].T; i++) v[i] |= w[i]; } } return &v[0]; };
    Reach R[2];
    for (int a = -1; a <= (int)AL.size(); a++) {                          // a = -1: nothing is written (only after a stem, `apart`); 0: the fork writes; else AL[a-1]
        int la = a < 1 ? 0 : (int)AL[a - 1].rs.size(); if (la + 1 > rmax) continue;
        for (int q = 0; q < 2; q++) reach(q, a < 0 ? none[q] : a ? AL[a - 1].tab[q] : id[q], R[q]);
        if (a >= 0) for (int b = 0; b <= (int)DL.size(); b++) {
            int lb = b ? (int)DL[b - 1].rs.size() : 0; if (la + lb + 1 > rmax) continue;
            for (auto& h : HD) {
                if (h.len + la + lb > rmax) continue;
                if (h.conv && R6 && (!a || !b)) continue;
                if (R7 && ((!a && b && DL[b - 1].cast) || (!b && a && AL[a - 1].cast))) continue;
                if (SOFT && h.conv && ((a && AL[a - 1].pos) || (b && DL[b - 1].pos))) continue;
                if (!keep()) continue;
                sigInit(g); for (int q = 0; q < 2; q++) evalFork(g, q, h, R[q], [&](int e) { return maskOf(b, q, e); });
                nPhases++; f(g, h.len + la + lb, [&]() { return py(h.stem ? h.stem->rs : Ln(), forkS(h.j), a ? ps(AL[a - 1].rs) : "None", b ? ps(DL[b - 1].rs) : "None"); });
            }
        }
        if (a != 0) for (int b = 0; b <= (int)DL.size(); b++) for (auto& st : SL) {         // stem, then `apart`. b = 0: nothing is decided
            int lb = b ? (int)DL[b - 1].rs.size() : 0; if ((int)st.rs.size() + la + lb > rmax) continue;
            if (SOFT && st.conv && ((a > 0 && AL[a - 1].pos) || (b && DL[b - 1].pos))) continue;
            if (!keep()) continue;
            sigInit(g); for (int q = 0; q < 2; q++) evalStemApart(g, q, st, R[q], b ? DL[b - 1].info[q] : dnone[q]);
            nPhases++; f(g, st.rs.size() + la + lb, [&]() { return py(st.rs, "('apart',)", a > 0 ? ps(AL[a - 1].rs) : "None", b ? ps(DL[b - 1].rs) : "None"); });
        }
    }
    for (int a = 0; a <= (int)AI.size(); a++) for (int b = 0; b <= (int)DI.size(); b++) {
        int la = a ? AI[a - 1].rs.size() : 0, lb = b ? DI[b - 1].rs.size() : 0; if (la + lb > rmax) continue;
        if (!keep()) continue;
        sigInit(g); for (int q = 0; q < 2; q++) evalApart(g, q, a ? AI[a - 1].tab[q] : noneIn[q], b ? DI[b - 1].info[q] : dnoneIn[q]);
        nPhases++; f(g, la + lb, [&]() { return py(Ln(), "('apart',)", a ? ps(AI[a - 1].rs) : "None", b ? ps(DI[b - 1].rs) : "None"); });
    }
}
