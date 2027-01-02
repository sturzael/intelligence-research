// Exhaustive comparison of a small system (N machines) with a larger or other one (n machines), for ALL algorithms of the language whose guards lie in one
// chain and whose shares are written over d: any number of rounds per phase, any number of phases, leaders, timestamps, randomness.
//
// Idea. A path, a fork or a phase is represented by its exact effect for N machines and for n machines ("signature").
// Everything is built from signatures by monotone operations (union, composition). A signature is kept only if no other one does less with N machines
// and more with n machines: replacing a phase by such a better one keeps every counterexample "bad with n, fine with N". Then we search all words of phases.
//
// Queries:  agree : n can disagree, N cannot        (claim 1)
//           cons  : n can hang, N can neither hang nor disagree   (claim 2)
//           term  : n can hang, N cannot hang (N may disagree)    (claim 4)
//           all   : N solves consensus, n does not
//           valid : from equal inputs v, n can decide the other value and N cannot (only matters with randomness)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
enum { ANY, MINP, MOST, ALLP, MTS };
static const char* PN[] = {"any", "min", "mst", "all", "mts"};
struct Guard { int need, pred; };
struct Net { int cp, hear, same, ls; };            // cp 0 all-to-all, 1 cast (leader sends), 2 conv (everybody sends to the leader)
struct Rnd { Net w; Guard g; string s; };
struct Jnt { Net w; Guard g, h; string s; };
static int d; static bool LEAD, TS, RAND, SOFT = false, R7 = true, TIEANY = false, FULLTS = false; static vector<Guard> chain_; static vector<int> LtTab;   // LtTab[s0*(d+1)+s1]
static bool needAg[2], needHg[2];
static bool verbose = true;

static string gs(Guard g) { return string(PN[g.pred]) + to_string(g.need); }
static string ns(Net w) {
    if (w.cp == 1) return w.ls ? "Bl" : w.same ? "Bs" : "B-";
    string h = w.hear < 0 ? "-" : to_string(w.hear);
    return (w.cp == 2 ? "C" : "A") + h + (w.same ? "s" : "");
}

struct Sys {
    int m; vector<array<int, 3>> E; vector<vector<vector<int>>> eid;        // ephemeral field: zeros, ones, leader's value (2 = blank)
    vector<array<int, 2>> U; vector<vector<int>> uid; int nEff, WE, W3, WD;   // effects of a phase on the inputs
    int nE;
    vector<array<int, 3>> I;                                                 // what an input field looks like to a reader: plain (zeros, ones, leader's value), ts (m0, m1, 0)
    vector<vector<u64>> expand_;                                             // effect -> triples (effect, update of the watched machine)
    int keep;
    void init(int mm) {
        m = mm; eid.assign(m + 1, vector<vector<int>>(m + 1, vector<int>(3, -1))); uid.assign(m + 1, vector<int>(m + 1, -1));
        for (int a = 0; a <= m; a++) for (int b = 0; a + b <= m; b++) {
            uid[a][b] = U.size(); U.push_back({a, b});
            if (a) { eid[a][b][0] = E.size(); E.push_back({a, b, 0}); }
            if (b) { eid[a][b][1] = E.size(); E.push_back({a, b, 1}); }
            if (a + b < m) { eid[a][b][2] = E.size(); E.push_back({a, b, 2}); }
        }
        nE = E.size(); nEff = U.size() * (RAND ? 2 : 1) + (RAND ? 1 : 0); keep = RAND ? nEff - 1 : uid[0][0];
        WE = (nEff + 63) / 64; W3 = (3 * nEff + 63) / 64; WD = (4 * nE + 63) / 64;
        if (TS) { for (int h = 0; h < m; h++) { I.push_back({m, h, 0}); I.push_back({h, m, 0}); } if (TIEANY) for (int q = 1; q; q = 0) I.push_back({m, m, 0}); }
        else for (int b = 0; b <= m; b++) { if (b < m) I.push_back({m - b, b, 0}); if (b) I.push_back({m - b, b, 1}); }
        expand_.assign(nEff, vector<u64>(W3, 0));
        for (int e = 0; e < nEff; e++) {
            auto put = [&](int g) { int k = 3 * e + g; expand_[e][k / 64] |= 1ull << (k % 64); };
            if (RAND && e == keep) { put(2); continue; }
            auto u = U[e % U.size()]; if (u[0]) put(0); if (u[1]) put(1); if (u[0] + u[1] < m) put(2);
        }
        initTiles();
    }
    // allowed outputs of a guard: bit 0 = value 0, bit 1 = value 1, bit 2 = blank
    int out(Guard g, int h0, int h1) const {
        if (!(g.need * m < d * (h0 + h1))) return 4;
        switch (g.pred) {
            case ANY: return (h0 ? 1 : 0) | (h1 ? 2 : 0);
            case ALLP: return h1 == 0 ? 1 : h0 == 0 ? 2 : 4;
            case MINP: return h0 ? 1 : 2;
            case MOST: return h0 < h1 ? 2 : 1;
        }
        abort();
    }
    static int tile(int a, int b) { int t = 0; for (int i = 0; i < 3; i++) if (a >> i & 1) for (int j = 0; j < 3; j++) if (b >> j & 1) t |= 1 << (3 * i + j); return t; }
    // menus of joint updates (9 bit masks); for cp 2 the menu is the leader's. joint=false: second component is a dummy blank
    vector<int> menus(const array<int, 3>& x, bool inp, Net w, Guard g, const Guard* h) const {
        set<int> res; int un = 0;
        auto add = [&](int t) { if (w.same && w.cp == 0) res.insert(t); un |= t; };
        if (w.cp == 1) {
            int v = x[2]; int tv = tile(1 << v, h ? 1 << v : 4), tb = tile(4, 4);
            if (w.ls) return {tv}; if (w.same) return tv == tb ? vector<int>{tb} : vector<int>{tv, tb}; return {tv | tb};
        }
        auto okc = [&](int c) { return w.hear < 0 || w.hear * m < d * c; };
        if (inp && TS) {
            auto one = [&](int s, int v) { int a = g.need * m < d * s ? 1 << v : 4, b = h ? (h->need * m < d * s ? 1 << v : 4) : 4; if (okc(s)) add(tile(a, b)); };
            if (okc(0)) add(tile(4, 4));
            for (int v = 0; v < 2; v++) for (int s = 1; s <= x[v]; s++) one(s, v);
        } else {
            int ab = m - x[0] - x[1];
            for (int h0 = 0; h0 <= x[0]; h0++) for (int h1 = 0; h1 <= x[1]; h1++) for (int hb = 0; hb <= ab; hb++) if (okc(h0 + h1 + hb)) add(tile(out(g, h0, h1), h ? out(*h, h0, h1) : 4));
        }
        if (w.cp == 0 && w.same) return vector<int>(res.begin(), res.end());
        return {un};
    }
    // ---- tiles: for a menu T of joint updates, which (y, z) can result
    unordered_map<int, vector<vector<u64>>> PT; unordered_map<int, vector<u64>> HH; int WEs;
    void initTiles() { WEs = (nE + 63) / 64; }
    void needT(int T) {
        if (PT.count(T)) return;
        vector<vector<u64>> P(nE, vector<u64>(WEs, 0)); vector<u64> H(W3, 0); vector<int> ts; for (int i = 0; i < 9; i++) if (T >> i & 1) ts.push_back(i);
        vector<int> cnt(9, 0);
        function<void(int, int)> rec = [&](int k, int left) {
            if (k + 1 == (int)ts.size()) {
                cnt[ts[k]] = left; int y0 = 0, y1 = 0, z0 = 0, z1 = 0;
                for (int t : ts) { if (t / 3 == 0) y0 += cnt[t]; if (t / 3 == 1) y1 += cnt[t]; if (t % 3 == 0) z0 += cnt[t]; if (t % 3 == 1) z1 += cnt[t]; }
                for (int t : ts) if (cnt[t]) {
                    int y = eid[y0][y1][t / 3], z = eid[z0][z1][t % 3]; P[y][z / 64] |= 1ull << (z % 64);
                    if (t % 3 == 2) { int q = 3 * uid[y0][y1] + t / 3; H[q / 64] |= 1ull << (q % 64); }
                }
                cnt[ts[k]] = 0; return;
            }
            for (int c = 0; c <= left; c++) { cnt[ts[k]] = c; rec(k + 1, left - c); } cnt[ts[k]] = 0;
        };
        rec(0, m); PT[T] = P; HH[T] = H;
    }
    // successors of a single round
    void succ(const array<int, 3>& x, bool inp, const Rnd& r, vector<u64>& out_) const {
        out_.assign(WEs, 0);
        for (int T : menus(x, inp, r.w, r.g, nullptr)) {
            int M = 0; for (int i = 0; i < 3; i++) if (T >> (3 * i + 2) & 1) M |= 1 << i;
            if (r.w.cp == 2) { for (int g = 0; g < 3; g++) if (M >> g & 1) { int y = eid[g == 0][g == 1][g]; out_[y / 64] |= 1ull << (y % 64); } continue; }
            for (int y = 0; y < nE; y++) { auto& e = E[y]; if ((e[0] && !(M & 1)) || (e[1] && !(M & 2)) || (e[0] + e[1] < m && !(M & 4))) continue; out_[y / 64] |= 1ull << (y % 64); }
        }
    }
};
static Sys S[2];

struct Sig { vector<u64> w; string s; int attr; };
struct Pool {                                       // keeps only signatures that are not beaten by another one
    size_t split = 0; vector<Sig> v; vector<char> dead; unordered_set<u64> seen; size_t tried = 0;
    static u64 hash(const vector<u64>& w, int a) { u64 h = 1469598103934665603ull + a * 977; for (u64 x : w) { h ^= x; h *= 1099511628211ull; h ^= h >> 29; } return h; }
    bool beats(const vector<u64>& q, int qa, const vector<u64>& p, int pa) const {
        if (qa & ~pa) return false;
        for (size_t i = 0; i < split; i++) if (q[i] & ~p[i]) return false;
        for (size_t i = split; i < p.size(); i++) if (p[i] & ~q[i]) return false;
        return true;
    }
    bool add(vector<u64> w, const string& s, int attr = 0) {
        tried++; if (!seen.insert(hash(w, attr)).second) return false;
        for (size_t i = 0; i < v.size(); i++) if (!dead[i] && beats(v[i].w, v[i].attr, w, attr)) return false;
        for (size_t i = 0; i < v.size(); i++) if (!dead[i] && beats(w, attr, v[i].w, v[i].attr)) dead[i] = 1, vector<u64>().swap(v[i].w);
        v.push_back({move(w), s, attr}); dead.push_back(0); return true;
    }
    size_t alive() const { size_t c = 0; for (char x : dead) c += !x; return c; }
    void compact() { vector<Sig> u; for (size_t i = 0; i < v.size(); i++) if (!dead[i]) u.push_back(move(v[i])); v = move(u); dead.assign(v.size(), 0); }
};

static int attrOf(const Net& w, int need) { return (w.cp == 1 ? 1 : 0) | (SOFT && need > 0 ? 2 : 0); }      // bit 0: starts with a cast round, bit 1 (flag soft only): starts with a positive share
static vector<Rnd> RE, RI; static vector<Jnt> JE, JI;                       // rounds that send an ephemeral field / the inputs
static vector<vector<vector<u64>>> sucE[2], sucI[2];                           // [size][round][x] -> bitset of y
static void makeRounds() {
    vector<Net> nets; for (int s = 0; s < 2; s++) for (int h = -1; h < d; h++) nets.push_back({0, h, s, 0});
    if (LEAD) { nets.push_back({1, -1, 0, 0}); nets.push_back({1, -1, 1, 0}); nets.push_back({1, -1, 0, 1}); for (int h = -1; h < d; h++) nets.push_back({2, h, 0, 0}); }
    auto fits = [&](Net w, Guard g, bool inp) {
        if (w.cp == 1) return g.need == 0 && g.pred == ANY && !(inp && TS);
        if (!inp && (g.pred == MINP || g.pred == MOST || g.pred == MTS)) return false;
        if (inp && TS && g.pred != MTS) return false;
        return w.hear < 0 || g.need == 0 || g.need == w.hear;
    };
    for (auto& w : nets) for (auto& g : chain_) {
        if (fits(w, g, false)) RE.push_back({w, g, ns(w) + ":" + gs(g)});
        if (fits(w, g, true)) RI.push_back({w, g, ns(w) + ":" + gs(g)});
        for (auto& h : chain_) {
            if (fits(w, g, false) && fits(w, h, false)) JE.push_back({w, g, h, ns(w) + ":" + gs(g) + "," + gs(h)});
            if (fits(w, g, true) && fits(w, h, true)) JI.push_back({w, g, h, ns(w) + ":" + gs(g) + "," + gs(h)});
        }
    }
    for (int k = 0; k < 2; k++) {
        sucE[k].assign(RE.size(), vector<vector<u64>>(S[k].nE)); for (size_t r = 0; r < RE.size(); r++) for (int x = 0; x < S[k].nE; x++) S[k].succ(S[k].E[x], false, RE[r], sucE[k][r][x]);
        sucI[k].assign(RI.size(), vector<vector<u64>>(S[k].I.size())); for (size_t r = 0; r < RI.size(); r++) for (size_t x = 0; x < S[k].I.size(); x++) S[k].succ(S[k].I[x], true, RI[r], sucI[k][r][x]);
    }
}
#define EACH(bits, W, var) for (int _w = 0; _w < (W); _w++) for (u64 _b = (bits)[_w]; _b; _b &= _b - 1) if (int var = _w * 64 + __builtin_ctzll(_b); true)

// ---- generic: signature laid out as [size 0: per state, B0 words][size 1: per state, B1 words]
struct Lay { int B[2]; int n[2]; size_t off(int k, int x) const { return (k ? (size_t)n[0] * B[0] : 0) + (size_t)x * B[k]; } size_t tot() const { return (size_t)n[0] * B[0] + (size_t)n[1] * B[1]; } size_t split() const { return (size_t)n[0] * B[0]; } };
static Lay LI, LD, LF, LIi, LDi, LFi;
static vector<u64> prepend(const vector<u64>& w, const Lay& from, const Lay& to, const vector<vector<vector<u64>>>* suc, int r) {
    vector<u64> q(to.tot(), 0);
    for (int k = 0; k < 2; k++) for (int x = 0; x < to.n[k]; x++) { u64* o = &q[to.off(k, x)]; EACH(suc[k][r][x], S[k].WEs, y) { const u64* p = &w[from.off(k, y)]; for (int i = 0; i < to.B[k]; i++) o[i] |= p[i]; } }
    return q;
}
static int fOff(int k, int o) { return needAg[k] ? o * S[k].WE : 0; }            // ag outcome o in {none, 0, 1, both}
static int hOff(int k) { return needAg[k] ? 4 * S[k].WE : 0; }
static vector<u64> D0; static vector<vector<u64>> I0;                            // direct ends. I0[0] normal, I0[1] lucky
static vector<string> I0name = {".", "!"};

static void orExpand(int k, u64* o, const u64* m) { EACH(m, S[k].WE, e) for (int i = 0; i < S[k].W3; i++) o[i] |= S[k].expand_[e][i]; }

// Joint round: F(x) from menus
struct JPre { vector<vector<int>> men[2]; };                                     // men[k][x] = list of menus
static vector<JPre> preJ(const vector<Jnt>& J, bool inp) {
    vector<JPre> R(J.size());
    for (size_t j = 0; j < J.size(); j++) for (int k = 0; k < 2; k++) {
        auto& X = inp ? S[k].I : S[k].E; R[j].men[k].resize(X.size());
        for (size_t x = 0; x < X.size(); x++) { R[j].men[k][x] = S[k].menus(X[x], inp, J[j].w, J[j].g, &J[j].h); if (J[j].w.cp != 2) for (int T : R[j].men[k][x]) S[k].needT(T); }
    }
    return R;
}
// contribution of one menu T (cp 0/1) or leader menu (cp 2) for given I, D
static void menuF(int k, int T, bool conv, const u64* I, const u64* Dd, bool bothDirect, int lucky, vector<u64>& out) {
    Sys& s = S[k]; int B = LF.B[k]; out.assign(B, 0);
    auto dbit = [&](int z, int b) { int q = 4 * z + b; return Dd[q / 64] >> (q % 64) & 1; };
    auto take = [&](int y, int z) {
        const u64* iy = I + (size_t)y * s.WE;
        if (needAg[k]) { for (int i = 0; i < s.WE; i++) out[i] |= iy[i]; for (int b = 0; b < 3; b++) if (dbit(z, b)) for (int i = 0; i < s.WE; i++) out[fOff(k, b + 1) + i] |= iy[i]; }
        if (needHg[k] && !bothDirect && dbit(z, 3)) orExpand(k, &out[hOff(k)], iy);
    };
    if (conv) { for (int t = 0; t < 9; t++) if (T >> t & 1) take(s.eid[t / 3 == 0][t / 3 == 1][t / 3], s.eid[t % 3 == 0][t % 3 == 1][t % 3]); return; }
    auto& P = s.PT[T];
    static vector<u64> Z[4]; for (int b = 0; b < 4; b++) Z[b].assign(s.WEs, 0);
    for (int z = 0; z < s.nE; z++) for (int b = 0; b < 4; b++) if (dbit(z, b)) Z[b][z / 64] |= 1ull << (z % 64);
    for (int y = 0; y < s.nE; y++) {
        const u64* iy = I + (size_t)y * s.WE; bool any = false; for (int i = 0; i < s.WEs; i++) any |= P[y][i] != 0; if (!any) continue;
        auto hit = [&](int b) { for (int i = 0; i < s.WEs; i++) if (P[y][i] & Z[b][i]) return true; return false; };
        if (needAg[k]) { for (int i = 0; i < s.WE; i++) out[i] |= iy[i]; for (int b = 0; b < 3; b++) if (hit(b)) for (int i = 0; i < s.WE; i++) out[fOff(k, b + 1) + i] |= iy[i]; }
        if (needHg[k] && !bothDirect && hit(3)) orExpand(k, &out[hOff(k)], iy);
    }
    if (needHg[k] && bothDirect) {
        auto& H = s.HH[T]; int sh = lucky ? 3 * (int)s.U.size() : 0;
        EACH(H, s.W3, q) { int p = q + sh; out[hOff(k) + p / 64] |= 1ull << (p % 64); }
    }
}
static size_t cntF = 0;
static void joints(const vector<Jnt>& J, const vector<JPre>& pre, const Lay& LX, Pool& Ip, Pool& Dp, const function<void(vector<u64>&&, const string&)>& emit) {
    vector<const Sig*> Is, Ds; static vector<Sig> Idir, Ddir; Idir.clear(); Ddir.clear();
    for (size_t i = 0; i < I0.size(); i++) Idir.push_back({I0[i], I0name[i], 0}); Ddir.push_back({D0, ".", 0});
    size_t nI0 = Idir.size(); for (auto& x : Idir) Is.push_back(&x); for (size_t i = 0; i < Ip.v.size(); i++) if (!Ip.dead[i]) Is.push_back(&Ip.v[i]);
    Ds.push_back(&Ddir[0]); for (size_t i = 0; i < Dp.v.size(); i++) if (!Dp.dead[i]) Ds.push_back(&Dp.v[i]);
    for (size_t a = 0; a < Is.size(); a++) for (size_t b = 0; b < Ds.size(); b++) {
        bool id = a < nI0, dd = b == 0;
        unordered_map<int, vector<u64>> memo[2][2];
        for (size_t j = 0; j < J.size(); j++) {
            bool conv = J[j].w.cp == 2; if (conv && (id || dd)) continue;                       // R6
            if (conv && ((Is[a]->attr | Ds[b]->attr) & 2)) continue;                             // soft: no positive share directly after a convergecast
            if (R7 && ((id && Ds[b]->attr & 1) || (dd && Is[a]->attr & 1))) continue;                    // R7
            vector<u64> q(LX.tot(), 0);
            for (int k = 0; k < 2; k++) for (int x = 0; x < LX.n[k]; x++) for (int T : pre[j].men[k][x]) {
                auto it = memo[k][conv].find(T);
                if (it == memo[k][conv].end()) { vector<u64> o; menuF(k, T, conv, &Is[a]->w[LI.off(k, 0)], &Ds[b]->w[LD.off(k, 0)], id && dd, id && a == 1, o); it = memo[k][conv].emplace(T, move(o)).first; }
                u64* p = &q[LX.off(k, x)]; for (int i = 0; i < LX.B[k]; i++) p[i] |= it->second[i];
            }
            cntF++; emit(move(q), "J " + J[j].s + " I[" + Is[a]->s + "] D[" + Ds[b]->s + "]");
        }
    }
}
// separate rounds: I' and D' are signatures over the state x itself
static vector<u64> apart(const Lay& LX, const Lay& LIx, const Lay& LDx, const vector<u64>& I, const vector<u64>& D) {
    vector<u64> q(LX.tot(), 0);
    for (int k = 0; k < 2; k++) for (int x = 0; x < LX.n[k]; x++) {
        Sys& s = S[k]; const u64* iy = &I[LIx.off(k, x)]; u64* o = &q[LX.off(k, x)];
        // D is laid out per state with 4 bits packed in one word when over inputs or ephemeral states: see LDx
        const u64* dz = &D[LDx.off(k, 0)]; auto dbit = [&](int b) { size_t p = 4 * (size_t)x + b; return dz[p / 64] >> (p % 64) & 1; };
        if (needAg[k]) { for (int i = 0; i < s.WE; i++) o[i] |= iy[i]; for (int b = 0; b < 3; b++) if (dbit(b)) for (int i = 0; i < s.WE; i++) o[fOff(k, b + 1) + i] |= iy[i]; }
        if (needHg[k] && dbit(3)) orExpand(k, o + hOff(k), iy);
    }
    return q;
}
// D signatures are packed: 4 bits per state. prepend for packed layout
static vector<u64> prependD(const vector<u64>& w, const Lay& from, const Lay& to, const vector<vector<vector<u64>>>* suc, int r, const int* nx) {
    vector<u64> q(to.tot(), 0);
    for (int k = 0; k < 2; k++) for (int x = 0; x < nx[k]; x++) {
        int acc = 0; const u64* p = &w[from.off(k, 0)]; EACH(suc[k][r][x], S[k].WEs, y) { size_t b = 4 * (size_t)y; acc |= p[b / 64] >> (b % 64) & 15; }
        size_t b = 4 * (size_t)x; q[to.off(k, 0) + b / 64] |= (u64)acc << (b % 64);
    }
    return q;
}

// ---------------------------------------------------------------- phases as relations on input states, and words of phases
struct World {                                                                 // one size
    int k; int nA, nH; int WA, WH;                                              // states without and with a watched machine
    vector<vector<vector<u64>>> apA;                                            // [effect][state] -> set of next states
    vector<vector<vector<u64>>> apH;                                            // [triple][state]
    vector<int> rdA, rdH; vector<vector<int>> rdsA, rdsH;                        // state -> reading states (several: the leader's input)
    vector<u64> startA, startH;
    void init(int kk) {
        k = kk; Sys& s = S[k]; int m = s.m, nU = s.U.size();
        auto setb = [](vector<u64>& v, int i) { v[i / 64] |= 1ull << (i % 64); };
        if (!TS) {
            nA = m + 1; nH = 2 * (m + 1); WA = (nA + 63) / 64; WH = (nH + 63) / 64;
            auto rds = [&](int b) { vector<int> r; for (size_t i = 0; i < s.I.size(); i++) if (s.I[i][1] == b) r.push_back(i); return r; };
            startA.assign(WA, 0); startH.assign(WH, 0); rdsA.resize(nA); rdsH.resize(nH);
            for (int b = 0; b <= m; b++) { setb(startA, b); rdsA[b] = rds(b); for (int pv = 0; pv < 2; pv++) if ((pv ? b : m - b) > 0) { setb(startH, 2 * b + pv); rdsH[2 * b + pv] = rds(b); } }
            apA.assign(s.nEff, vector<vector<u64>>(nA, vector<u64>(WA, 0))); apH.assign(3 * s.nEff, vector<vector<u64>>(nH, vector<u64>(WH, 0)));
            for (int e = 0; e < s.nEff; e++) for (int c1 = 0; c1 <= m; c1++) {
                bool kp = RAND && e == s.keep, lucky = RAND && !kp && e >= nU; auto u = kp ? array<int, 2>{0, 0} : s.U[e % nU]; int u0 = u[0], u1 = u[1];
                auto sl = [&](int c) { return (d * c + m - 1) / m; }; int bit = lucky ? LtTab[sl(u0) * (d + 1) + sl(u1)] : 0;
                int lo, hi; if (kp || !RAND) lo = max(u1, c1 - u0), hi = min(m - u0, c1 + u1); else if (lucky) lo = hi = u1 + bit * (m - u0 - u1); else lo = u1, hi = m - u0;
                for (int c = lo; c <= hi; c++) setb(apA[e][c1], c);
                for (int pv = 0; pv < 2; pv++) if ((pv ? c1 : m - c1) > 0) for (int g = 0; g < 3; g++) {
                    if (g == 0 && !u0) continue; if (g == 1 && !u1) continue; if (g == 2 && u0 + u1 >= m) continue;
                    int v0 = u0 - (g == 0), v1 = u1 - (g == 1), c = c1 - pv, mm = m - 1, l, h;
                    vector<int> np; if (g < 2) np = {g}; else if (kp || !RAND) np = {pv}; else if (lucky) np = {bit}; else np = {0, 1};
                    if (kp || !RAND) l = max(v1, c - v0), h = min(mm - v0, c + v1); else if (lucky) l = h = v1 + bit * (mm - v0 - v1); else l = v1, h = mm - v0;
                    for (int q : np) for (int cc = l; cc <= h; cc++) setb(apH[3 * e + g][2 * c1 + pv], 2 * (cc + q) + q);
                }
            }
        } else if (!FULLTS) {
            // abstract timestamped states = reading states (m0, m1): mv = size of the largest group whose latest value is v. One of the two is m.
            // Best case of an update: both values written -> (m, m - u0) because ties go to 0; only b written -> mb = m, other = min(other, m - ub).
            // The watched machine needs no class of its own: it can always be kept in the largest group of the value that is not the latest (see SEMANTICS.md).
            nA = nH = s.I.size(); WA = WH = (nA + 63) / 64; rdsA.resize(nA); for (int i = 0; i < nA; i++) rdsA[i] = {i}; rdsH = rdsA;
            auto find = [&](int a, int b) { for (int i = 0; i < nA; i++) if (s.I[i][0] == a && s.I[i][1] == b) return i; abort(); };
            startA.assign(WA, 0); for (int b = 0; b <= m; b++) setb(startA, TIEANY && b && b < m ? find(m, m) : b < m ? find(m, b) : find(0, m)); startH = startA;
            apA.assign(s.nEff, vector<vector<u64>>(nA, vector<u64>(WA, 0))); apH.assign(3 * s.nEff, vector<vector<u64>>(nA, vector<u64>(WA, 0)));
            for (int e = 0; e < nU; e++) for (int i = 0; i < nA; i++) {
                int u0 = s.U[e][0], u1 = s.U[e][1], a = s.I[i][0], b = s.I[i][1];
                if (u0 && u1) { a = m; b = TIEANY ? m : m - u0; } else if (u0) { a = m; b = min(b, m - u0); } else if (u1) { b = m; a = min(a, m - u1); }
                int j = find(a, b); setb(apA[e][i], j); for (int g = 0; g < 3; g++) setb(apH[3 * e + g][i], j);
            }
        } else {
            // full states: list of time classes, oldest first, each (zeros, ones); watched machine: (class, value)
            typedef vector<pair<int, int>> St; map<St, int> id; vector<St> L;
            function<void(St&, int)> gen = [&](St& c, int left) { if (!left) { id[c] = L.size(); L.push_back(c); return; } for (int a = 0; a <= left; a++) for (int b = 0; a + b <= left; b++) if (a + b) { c.push_back({a, b}); gen(c, left - a - b); c.pop_back(); } };
            St e0; gen(e0, m); nA = L.size(); WA = (nA + 63) / 64;
            map<array<int, 3>, int> hid; vector<array<int, 3>> HL; for (int i = 0; i < nA; i++) for (int c = 0; c < (int)L[i].size(); c++) for (int v = 0; v < 2; v++) if (v ? L[i][c].second : L[i][c].first) { hid[{i, c, v}] = HL.size(); HL.push_back({i, c, v}); }
            nH = HL.size(); WH = (nH + 63) / 64;
            auto reading = [&](const St& c) {
                int mm[2] = {0, 0}, below = 0; for (size_t i = 0; i < c.size(); i++) { if (c[i].first) mm[0] = below + c[i].first + c[i].second; if (c[i].second) mm[1] = below + c[i].second + (TIEANY ? c[i].first : 0); below += c[i].first + c[i].second; }
                for (size_t i = 0; i < s.I.size(); i++) if (s.I[i][0] == mm[0] && s.I[i][1] == mm[1]) return (int)i; fprintf(stderr, "reading %d %d\n", mm[0], mm[1]); abort();
            };
            rdsA.resize(nA); for (int i = 0; i < nA; i++) rdsA[i] = {reading(L[i])}; rdsH.resize(nH); for (int i = 0; i < nH; i++) rdsH[i] = rdsA[HL[i][0]];
            startA.assign(WA, 0); startH.assign(WH, 0); for (int b = 0; b <= m; b++) { St c = {{m - b, b}}; setb(startA, id[c]); for (int v = 0; v < 2; v++) if (v ? b : m - b) setb(startH, hid[{id[c], 0, v}]); }
            apA.assign(s.nEff, vector<vector<u64>>(nA)); apH.assign(3 * s.nEff, vector<vector<u64>>(nH));
            for (int e = 0; e < nU; e++) for (int i = 0; i < nA; i++) apA[e][i].assign(WA, 0); for (int e = 0; e < 3 * nU; e++) for (int i = 0; i < nH; i++) apH[e][i].assign(WH, 0);
            for (int i = 0; i < nA; i++) {
                St c = L[i], r(c.size());
                function<void(size_t, int)> rec = [&](size_t q, int tot) {
                    if (q == c.size()) {                                          // r = what remains, tot = how many machines update
                        for (int u0 = 0; u0 <= tot; u0++) {
                            int u1 = tot - u0; St t; vector<int> pos(c.size(), -1); for (size_t j = 0; j < r.size(); j++) if (r[j].first + r[j].second) { pos[j] = t.size(); t.push_back(r[j]); }
                            if (tot) t.push_back({u0, u1}); int j = id[t], e = s.uid[u0][u1]; setb(apA[e][i], j);
                            for (size_t cl = 0; cl < c.size(); cl++) for (int v = 0; v < 2; v++) {
                                int had = v ? c[cl].second : c[cl].first, has = v ? r[cl].second : r[cl].first; if (!had) continue; int h = hid[{i, (int)cl, v}];
                                if (has) setb(apH[3 * e + 2][h], hid[{j, pos[cl], v}]);
                                if (has < had) { if (u0) setb(apH[3 * e][h], hid[{j, (int)t.size() - 1, 0}]); if (u1) setb(apH[3 * e + 1][h], hid[{j, (int)t.size() - 1, 1}]); }
                            }
                        }
                        return;
                    }
                    for (int a = 0; a <= c[q].first; a++) for (int b = 0; b <= c[q].second; b++) { r[q] = {c[q].first - a, c[q].second - b}; rec(q + 1, tot + a + b); }
                };
                rec(0, 0);
            }
        }
    }
};
static World W_[2];

// phase signature for the word search. plain: compose with the input states so that equal behaviour is recognised. ts: keep it per reading state.
static Lay LP; static int nPs[2];
static vector<u64> phaseSig(const vector<u64>& q) {
    if (TS) return q;
    vector<u64> r(LP.tot(), 0);
    for (int k = 0; k < 2; k++) { World& w = W_[k]; Sys& s = S[k];
        for (int st = 0; st < nPs[k]; st++) { u64* o = &r[LP.off(k, st)];           // st is c1. words: ag 4 * WA, then hang 2 * WH (watched value 0, 1)
            if (needAg[k]) for (int x : w.rdsA[st]) for (int oc = 0; oc < 4; oc++) { const u64* e = &q[LFi.off(k, x) + fOff(k, oc)]; EACH(e, s.WE, ef) for (int i = 0; i < w.WA; i++) o[oc * w.WA + i] |= w.apA[ef][st][i]; }
            if (needHg[k]) for (int pv = 0; pv < 2; pv++) for (int x : w.rdsH[2 * st + pv]) { const u64* e = &q[LFi.off(k, x) + hOff(k)]; EACH(e, s.W3, ef) for (int i = 0; i < w.WH; i++) o[(needAg[k] ? 4 * w.WA : 0) + pv * w.WH + i] |= w.apH[ef][2 * st + pv][i]; }
        } }
    return r;
}
struct Conf { vector<u64> A[2], H[2]; bool bad[2]; };                            // A: 3 * WA words (decided so far: nothing, 0, 1)
static bool emptyv(const vector<u64>& v) { for (u64 x : v) if (x) return false; return true; }
static Conf stepWord(const Conf& c, const vector<u64>& p) {
    Conf r;
    for (int k = 0; k < 2; k++) { World& w = W_[k]; Sys& s = S[k]; r.bad[k] = c.bad[k];
        if (needAg[k]) { r.A[k].assign(3 * w.WA, 0);
            for (int f = 0; f < 3; f++) EACH(&c.A[k][f * w.WA], w.WA, st) for (int oc = 0; oc < 4; oc++) {
                int fs = f | oc; vector<u64> nx(w.WA, 0);                          // f: 0 none, 1 = decided 0, 2 = decided 1; oc: bits likewise
                if (TS) { for (int x : w.rdsA[st]) { const u64* e = &p[LFi.off(k, x) + fOff(k, oc)]; EACH(e, s.WE, ef) for (int i = 0; i < w.WA; i++) nx[i] |= w.apA[ef][st][i]; } }
                else { const u64* e = &p[LP.off(k, st) + oc * w.WA]; for (int i = 0; i < w.WA; i++) nx[i] = e[i]; }
                if (emptyv(nx)) continue; if (fs == 3) r.bad[k] = true; else for (int i = 0; i < w.WA; i++) r.A[k][fs * w.WA + i] |= nx[i];
            } }
        if (needHg[k]) { r.H[k].assign(w.WH, 0);
            EACH(c.H[k], w.WH, st) { if (TS) { for (int x : w.rdsH[st]) { const u64* e = &p[LFi.off(k, x) + hOff(k)]; EACH(e, s.W3, ef) for (int i = 0; i < w.WH; i++) r.H[k][i] |= w.apH[ef][st][i]; } }
                else { const u64* e = &p[LP.off(k, st / 2) + (needAg[k] ? 4 * w.WA : 0) + (st % 2) * w.WH]; for (int i = 0; i < w.WH; i++) r.H[k][i] |= e[i]; } } }
    }
    return r;
}
static bool better(const Conf& a, const Conf& b) {                                // a at least as promising as b
    if (a.bad[0] && !b.bad[0]) return false; if (b.bad[1] && !a.bad[1]) return false;
    for (size_t i = 0; i < a.A[0].size(); i++) if (a.A[0][i] & ~b.A[0][i]) return false; for (size_t i = 0; i < a.H[0].size(); i++) if (a.H[0][i] & ~b.H[0][i]) return false;
    for (size_t i = 0; i < a.A[1].size(); i++) if (b.A[1][i] & ~a.A[1][i]) return false; for (size_t i = 0; i < a.H[1].size(); i++) if (b.H[1][i] & ~a.H[1][i]) return false;
    return true;
}

// ---------------------------------------------------------------- evaluation of an explicit word of phases (for cross-checks and replays)
static vector<string> split(const string& s) { stringstream q(s); vector<string> r; string t; while (q >> t) r.push_back(t); return r; }
template <class V> static int findR(const V& v, string s) { for (size_t i = 0; i < v.size(); i++) if (v[i].s == s) return i; fprintf(stderr, "unknown round %s\n", s.c_str()); exit(3); }
static vector<u64> evalPhase(const string& line) {
    size_t a = line.find("I["), b = line.find("] D["), c = line.rfind("]"); auto head = split(line.substr(0, a)); auto Is = split(line.substr(a + 2, b - a - 2)), Ds = split(line.substr(b + 4, c - b - 4));
    string joint; if (head.back() == "P") head.pop_back(); else { joint = head.back(); head.pop_back(); if (head.empty() || head.back() != "J") { fprintf(stderr, "parse %s\n", line.c_str()); exit(3); } head.pop_back(); }
    bool root = head.empty(); int nx[2] = {root ? (int)S[0].I.size() : S[0].nE, root ? (int)S[1].I.size() : S[1].nE}, nxE[2] = {S[0].nE, S[1].nE}; const Lay &LX = root ? LFi : LF, &LIx = root ? LIi : LI, &LDx = root ? LDi : LD; auto& suc = root ? sucI : sucE; auto& R0 = root ? RI : RE;
    Pool Ip, Dp; Ip.split = LI.split(); Dp.split = LD.split();
    bool lucky = !Is.empty() && Is.back().back() == '!'; if (lucky) Is.back().pop_back(); if (!Is.empty() && (Is[0] == "" || Is[0] == ".")) Is.clear(), Is.push_back(".");
    vector<u64> q;
    if (joint.empty()) {
        vector<u64> iw(LIx.tot(), 0), dw(LDx.tot(), 0);
        if (Is[0] == "-") { for (int k = 0; k < 2; k++) for (int y = 0; y < nx[k]; y++) iw[LIx.off(k, y) + S[k].keep / 64] |= 1ull << (S[k].keep % 64); }
        else { auto w = I0[lucky]; for (size_t i = Is.size(); i-- > 0;) w = i ? prepend(w, LI, LI, sucE, findR(RE, Is[i])) : prepend(w, LI, LIx, suc, findR(R0, Is[i])); iw = w; }
        if (Ds[0] == "-") { for (int k = 0; k < 2; k++) for (int y = 0; y < nx[k]; y++) { size_t z = 4 * (size_t)y; dw[LDx.off(k, 0) + z / 64] |= 8ull << (z % 64); } }
        else { auto w = D0; for (size_t i = Ds.size(); i-- > 0;) w = i ? prependD(w, LD, LD, sucE, findR(RE, Ds[i]), nxE) : prependD(w, LD, LDx, suc, findR(R0, Ds[i]), nx); dw = w; }
        q = apart(LX, LIx, LDx, iw, dw);
    } else {
        vector<Jnt> J1 = {(root ? JI : JE)[findR(root ? JI : JE, joint)]}; auto pre = preJ(J1, root); string wantI, wantD; int attrI = 0, attrD = 0; vector<u64> wi, wd;
        if (Is[0] == ".") wantI = I0name[lucky]; else { auto w = I0[lucky]; for (size_t i = Is.size(); i-- > 0;) w = prepend(w, LI, LI, sucE, findR(RE, Is[i])); Ip.v.push_back({w, "X", 0}); Ip.dead.push_back(0); wantI = "X"; }
        if (Ds[0] == ".") wantD = "."; else { auto w = D0; for (size_t i = Ds.size(); i-- > 0;) w = prependD(w, LD, LD, sucE, findR(RE, Ds[i]), nxE); Dp.v.push_back({w, "X", 0}); Dp.dead.push_back(0); wantD = "X"; }
        string tail = " I[" + wantI + "] D[" + wantD + "]"; (void)attrI; (void)attrD;
        joints(J1, pre, LX, Ip, Dp, [&](vector<u64>&& w, const string& s) { if (s.size() >= tail.size() && s.compare(s.size() - tail.size(), tail.size(), tail) == 0) q = move(w); });
        if (q.empty()) { fprintf(stderr, "joint not allowed: %s\n", line.c_str()); exit(3); }
    }
    for (size_t i = head.size(); i-- > 0;) q = i ? prepend(q, LF, LF, sucE, findR(RE, head[i])) : prepend(q, LF, LFi, sucI, findR(RI, head[i]));
    return phaseSig(q);
}
static int evalWords() {
    string line; Conf c; auto start = [&] { for (int k = 0; k < 2; k++) { c.bad[k] = false; c.A[k].assign(3 * W_[k].WA, 0); copy(W_[k].startA.begin(), W_[k].startA.end(), c.A[k].begin()); c.H[k] = W_[k].startH; } }; start(); bool any = false;
    auto flush = [&] { if (any) printf("%d %d %d %d\n", (int)c.bad[0], (int)!emptyv(c.H[0]), (int)c.bad[1], (int)!emptyv(c.H[1])); any = false; start(); };
    while (getline(cin, line)) { if (line.find("I[") == string::npos) { flush(); continue; } any = true; c = stepWord(c, evalPhase(line)); } flush(); return 0;
}

int main(int argc, char** argv) {
    // usage: search d N n query chain flags...     chain e.g. any0,any1,min1,all1   flags: lead ts rand lt=bits noR7 tieany quiet dump=file cap=number
    d = atoi(argv[1]); int N = atoi(argv[2]), n = atoi(argv[3]); string query = argv[4], ch = argv[5]; string dump; size_t cap = 400000; string lt; bool evalMode = false, coverMode = false, lemmaMode = false, given = false;
    for (int i = 6; i < argc; i++) { string a = argv[i]; if (a == "lead") LEAD = true; else if (a == "ts") TS = true; else if (a == "rand") RAND = true; else if (a == "noR7") R7 = false; else if (a == "soft") SOFT = true; else if (a == "tieany") TIEANY = true; else if (a == "fullts") FULLTS = true; else if (a == "quiet") verbose = false; else if (a == "eval") evalMode = true; else if (a == "cover") coverMode = true; else if (a == "lemma") lemmaMode = true; else if (a == "given") given = true;
        else if (a.rfind("lt=", 0) == 0) lt = a.substr(3); else if (a.rfind("dump=", 0) == 0) dump = a.substr(5); else if (a.rfind("cap=", 0) == 0) cap = atol(a.c_str() + 4); else { fprintf(stderr, "flag? %s\n", a.c_str()); return 2; } }
    stringstream ss(ch); string tk; while (getline(ss, tk, ',')) { Guard g; g.need = tk[3] - '0'; string p = tk.substr(0, 3); g.pred = -1; for (int i = 0; i < 5; i++) if (p == PN[i]) g.pred = i; if (g.pred < 0) { fprintf(stderr, "guard?\n"); return 2; } chain_.push_back(g); }
    bool valid = query == "valid"; if (valid) query = "agree";      // non-triviality: start from equal inputs v, treated as if v were already decided
    if (query == "agree") needAg[0] = needAg[1] = true; else if (query == "cons") needAg[0] = needHg[0] = needHg[1] = true; else if (query == "term") needHg[0] = needHg[1] = true; else if (query == "all") needAg[0] = needAg[1] = needHg[0] = needHg[1] = true; else return 2;
    LtTab.assign((d + 1) * (d + 1), 0); for (int a = 0; a <= d; a++) for (int b = 0; b <= d; b++) LtTab[a * (d + 1) + b] = a ? 0 : 1;      // Ben-Or's: 0 if somebody wrote 0, else 1
    if (!lt.empty()) for (size_t i = 0; i < LtTab.size(); i++) LtTab[i] = lt[i] - '0';
    S[0].init(N); S[1].init(n); makeRounds(); for (int k = 0; k < 2; k++) W_[k].init(k);
    for (int k = 0; k < 2; k++) {
        int B = (needAg[k] ? 4 * S[k].WE : 0) + (needHg[k] ? S[k].W3 : 0); int nI = S[k].I.size();
        LI.B[k] = S[k].WE; LI.n[k] = S[k].nE; LIi.B[k] = S[k].WE; LIi.n[k] = nI; LF.B[k] = B; LF.n[k] = S[k].nE; LFi.B[k] = B; LFi.n[k] = nI;
        LD.B[k] = S[k].WD; LD.n[k] = 1; LDi.B[k] = (4 * nI + 63) / 64; LDi.n[k] = 1;
        nPs[k] = S[k].m + 1; LP.n[k] = nPs[k]; LP.B[k] = (needAg[k] ? 4 * W_[k].WA : 0) + (needHg[k] ? 2 * W_[k].WH : 0);
    }
    if (verbose) printf("d=%d N=%d n=%d %s chain %s%s%s%s | rounds: %zu/%zu single, %zu/%zu joint (ephemeral/input)\n", d, N, n, query.c_str(), ch.c_str(), LEAD ? " lead" : "", TS ? " ts" : "", RAND ? " rand" : "", RE.size(), RI.size(), JE.size(), JI.size());
    // direct ends
    D0.assign(LD.tot(), 0); for (int k = 0; k < 2; k++) for (int z = 0; z < S[k].nE; z++) { auto& e = S[k].E[z]; int b = 0; if (needAg[k]) b |= (e[0] ? 1 : 0) | (e[1] ? 2 : 0) | (e[0] && e[1] ? 4 : 0); if (needHg[k] && e[0] + e[1] < S[k].m) b |= 8; size_t q = 4 * (size_t)z; D0[LD.off(k, 0) + q / 64] |= (u64)b << (q % 64); }
    for (int l = 0; l < (RAND ? 2 : 1); l++) { vector<u64> w(LI.tot(), 0); for (int k = 0; k < 2; k++) for (int y = 0; y < S[k].nE; y++) { auto& e = S[k].E[y]; int ef = S[k].uid[e[0]][e[1]] + l * (int)S[k].U.size(); w[LI.off(k, y) + ef / 64] |= 1ull << (ef % 64); } I0.push_back(w); }
    if (evalMode) return evalWords();
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    Pool P; P.split = TS ? LFi.split() : LP.split(); bool complete = true;
    if (given) {                                                                   // phases from stdin instead of all phases
        string line; unordered_set<u64> sn; while (getline(cin, line)) { if (line.find("I[") == string::npos) continue; auto w = evalPhase(line); if (!sn.insert(Pool::hash(w, 0)).second) continue; P.v.push_back({w, line, 0}); P.dead.push_back(0); }
    } else {
    // paths
    Pool Dp, Ip; Dp.split = LD.split(); Ip.split = LI.split(); int nxE[2] = {S[0].nE, S[1].nE}, nxI[2] = {(int)S[0].I.size(), (int)S[1].I.size()};
    for (size_t r = 0; r < RE.size(); r++) if (RE[r].w.cp != 2) { Dp.add(prependD(D0, LD, LD, sucE, r, nxE), RE[r].s, attrOf(RE[r].w, RE[r].g.need)); for (size_t l = 0; l < I0.size(); l++) Ip.add(prepend(I0[l], LI, LI, sucE, r), RE[r].s + (l ? "!" : ""), attrOf(RE[r].w, RE[r].g.need)); }
    for (size_t i = 0; i < Dp.v.size(); i++) for (size_t r = 0; r < RE.size() && !Dp.dead[i]; r++) { if (RE[r].w.cp == 2 && Dp.v[i].attr & 2) continue; auto w = prependD(Dp.v[i].w, LD, LD, sucE, r, nxE); Dp.add(move(w), RE[r].s + " " + Dp.v[i].s, attrOf(RE[r].w, RE[r].g.need)); }
    Dp.compact();
    for (size_t i = 0; i < Ip.v.size(); i++) for (size_t r = 0; r < RE.size() && !Ip.dead[i]; r++) { if (RE[r].w.cp == 2 && Ip.v[i].attr & 2) continue; auto w = prepend(Ip.v[i].w, LI, LI, sucE, r); Ip.add(move(w), RE[r].s + " " + Ip.v[i].s, attrOf(RE[r].w, RE[r].g.need)); }
    Ip.compact();
    if (verbose) printf("  decision paths kept %zu (of %zu), input paths kept %zu (of %zu)  %.1fs\n", Dp.v.size(), Dp.tried, Ip.v.size(), Ip.tried, el()), fflush(stdout);
    // absent ends
    vector<u64> Iabs(LI.tot(), 0), Dabs(LD.tot(), 0), IabsI(LIi.tot(), 0), DabsI(LDi.tot(), 0);
    for (int k = 0; k < 2; k++) { int ke = S[k].keep; for (int y = 0; y < S[k].nE; y++) { Iabs[LI.off(k, y) + ke / 64] |= 1ull << (ke % 64); if (needHg[k]) { size_t q = 4 * (size_t)y; Dabs[LD.off(k, 0) + q / 64] |= 8ull << (q % 64); } }
        for (int y = 0; y < nxI[k]; y++) { IabsI[LIi.off(k, y) + ke / 64] |= 1ull << (ke % 64); if (needHg[k]) { size_t q = 4 * (size_t)y; DabsI[LDi.off(k, 0) + q / 64] |= 8ull << (q % 64); } } }
    // forks that read an ephemeral field, with any stem before them
    Pool F; F.split = LF.split();
    for (size_t a = 0; a <= Ip.v.size(); a++) for (size_t b = 0; b <= Dp.v.size(); b++) { if (a == Ip.v.size() && b == Dp.v.size()) continue;
        auto& iw = a < Ip.v.size() ? Ip.v[a].w : Iabs; auto& dw = b < Dp.v.size() ? Dp.v[b].w : Dabs; F.add(apart(LF, LI, LD, iw, dw), "P I[" + (a < Ip.v.size() ? Ip.v[a].s : string("-")) + "] D[" + (b < Dp.v.size() ? Dp.v[b].s : string("-")) + "]", ((a < Ip.v.size() ? Ip.v[a].attr : 0) | (b < Dp.v.size() ? Dp.v[b].attr : 0)) & 2); }
    F.compact(); if (verbose) printf("  separate forks kept %zu  %.1fs\n", F.v.size(), el()), fflush(stdout);
    auto preE = preJ(JE, false), preI = preJ(JI, true);
    joints(JE, preE, LF, Ip, Dp, [&](vector<u64>&& w, const string& s) { size_t c = s.find(':'); F.add(move(w), s, SOFT && (s[c + 4] != '0' || s[c + 9] != '0') ? 2 : 0); });
    F.compact(); if (verbose) printf("  with joint forks kept %zu (of %zu)  %.1fs\n", F.v.size(), F.tried, el()), fflush(stdout);
    for (size_t i = 0; i < F.v.size(); i++) { if (F.v.size() > cap) { complete = false; break; } for (size_t r = 0; r < RE.size() && !F.dead[i]; r++) { if (RE[r].w.cp == 2 && F.v[i].attr & 2) continue; auto w = prepend(F.v[i].w, LF, LF, sucE, r); F.add(move(w), RE[r].s + " " + F.v[i].s, SOFT && RE[r].g.need > 0 ? 2 : 0); } }
    F.compact(); if (verbose) printf("  with stems kept %zu (of %zu)%s  %.1fs\n", F.v.size(), F.tried, complete ? "" : " INCOMPLETE", el()), fflush(stdout);
    // phases
    auto addP = [&](const vector<u64>& w, const string& s) { P.add(phaseSig(w), s); };
    for (size_t i = 0; i < F.v.size(); i++) for (size_t r = 0; r < RI.size(); r++) if (!(RI[r].w.cp == 2 && F.v[i].attr & 2)) addP(prepend(F.v[i].w, LF, LFi, sucI, r), RI[r].s + " " + F.v[i].s);
    joints(JI, preI, LFi, Ip, Dp, [&](vector<u64>&& w, const string& s) { addP(w, s); });
    { Pool Ii, Di; Ii.split = LIi.split(); Di.split = LDi.split(); Ii.add(IabsI, "-"); Di.add(DabsI, "-");
      for (size_t r = 0; r < RI.size(); r++) { if (RI[r].w.cp != 2) { Di.add(prependD(D0, LD, LDi, sucI, r, nxI), RI[r].s); for (size_t l = 0; l < I0.size(); l++) Ii.add(prepend(I0[l], LI, LIi, sucI, r), RI[r].s + (l ? "!" : "")); }
        for (auto& x : Dp.v) if (!(RI[r].w.cp == 2 && x.attr & 2)) Di.add(prependD(x.w, LD, LDi, sucI, r, nxI), RI[r].s + " " + x.s); for (auto& x : Ip.v) if (!(RI[r].w.cp == 2 && x.attr & 2)) Ii.add(prepend(x.w, LI, LIi, sucI, r), RI[r].s + " " + x.s); }
      Ii.compact(); Di.compact(); for (auto& a : Ii.v) for (auto& b : Di.v) addP(apart(LFi, LIi, LDi, a.w, b.w), "P I[" + a.s + "] D[" + b.s + "]"); }
    P.compact(); }
    if (verbose) printf("  phases kept %zu (of %zu)  %.1fs\n", P.v.size(), P.tried, el()), fflush(stdout);
    if (!dump.empty()) { FILE* f = fopen(dump.c_str(), "w"); for (auto& x : P.v) { fprintf(f, "%s |", x.s.c_str()); for (u64 w : x.w) fprintf(f, " %llx", w); fprintf(f, "\n"); } fclose(f); }
    if (lemmaMode) {                                                               // the one-phase lemmas of ARGUMENT: checked for every kept phase (they are monotone, so that covers all phases)
        typedef vector<u64> BS; auto has = [](const BS& b, int i) { return b[i / 64] >> (i % 64) & 1; }; size_t cS = 0, cS2 = 0, cP = 0, cA = 0, cA2 = 0, fails = 0, cK = 0, cR = 0;
        auto slot = [&](int c) { return (d * c + n - 1) / n; };
        // per size: groups (g0, g1) of a state; plain: number of zeros and ones, ts: m0, m1
        auto grp = [&](int k, int st) -> array<int, 2> { if (TS) return {S[k].I[st][0], S[k].I[st][1]}; return {S[k].m - st, st}; };
        auto rel = [&](int a1, int a) { auto x = grp(0, a1), y = grp(1, a); return x[0] >= slot(y[0]) && x[1] >= slot(y[1]); };
        auto mostly = [&](int a1, int w) { return grp(0, a1)[w] >= d; };
        auto ofH = [&](int h) { return TS ? h : h / 2; };
        int nA0 = W_[0].nA, nA1 = W_[1].nA, nH0 = W_[0].nH, nH1 = W_[1].nH; auto okH = [&](int k, int h) { return TS || (h % 2 ? h / 2 > 0 : h / 2 < S[k].m); };
        for (auto& ph : P.v) {
            auto fail = [&](const char* what, int a, int b, int c) { if (fails++ < 5) printf("  LEMMA %s FAILS d=%d N=%d n=%d %s: small state %d, large state %d -> %d\n", what, d, N, n, ph.s.c_str(), a, b, c); };
            vector<array<BS, 4>> ag[2]; vector<BS> hg[2];
            for (int k = 0; k < 2; k++) { World& w = W_[k]; Sys& s = S[k]; ag[k].resize(w.nA); hg[k].assign(w.nH, BS(w.WH, 0));
                for (int st = 0; st < w.nA; st++) for (int oc = 0; oc < 4; oc++) { BS nx(w.WA, 0);
                    if (TS) { for (int x : w.rdsA[st]) { const u64* e = &ph.w[LFi.off(k, x) + fOff(k, oc)]; EACH(e, s.WE, ef) for (int i = 0; i < w.WA; i++) nx[i] |= w.apA[ef][st][i]; } }
                    else { const u64* e = &ph.w[LP.off(k, st) + oc * w.WA]; for (int i = 0; i < w.WA; i++) nx[i] = e[i]; }
                    ag[k][st][oc] = nx; }
                for (int st = 0; st < w.nH; st++) { if (!okH(k, st)) continue; if (TS) { for (int x : w.rdsH[st]) { const u64* e = &ph.w[LFi.off(k, x) + hOff(k)]; EACH(e, s.W3, ef) for (int i = 0; i < w.WH; i++) hg[k][st][i] |= w.apH[ef][st][i]; } }
                    else { const u64* e = &ph.w[LP.off(k, st / 2) + 4 * w.WA + (st % 2) * w.WH]; for (int i = 0; i < w.WH; i++) hg[k][st][i] |= e[i]; } } }
            // K: small inputs mostly w. (a) w can be decided; else no large machine ever decides, somebody can stay undecided from every small state, and (b) inputs can stay
            // mostly w, or (c) all large inputs end as one bit b, and from every small state all inputs can become b (also with somebody undecided)
            { bool liveL = false; int only = -2; for (int a = 0; a < nA1; a++) { for (int oc = 1; oc < 3; oc++) liveL |= !emptyv(ag[1][a][oc]); for (int x = 0; x < nA1; x++) if (has(ag[1][a][0], x)) { auto g = grp(1, x); int b = TS || (g[0] && g[1]) ? -1 : g[1] ? 1 : 0; only = only == -2 || only == b ? b : -1; } }
              int kinds = 0; for (int a1 = 0; a1 < nA0; a1++) for (int w = 0; w < 2; w++) if (mostly(a1, w)) { cK++;
                if (!emptyv(ag[0][a1][1 << w])) { kinds |= 1; continue; } if (liveL) { fail("K (a)", a1, -1, -1); continue; }
                bool stay = false; for (int x = 0; x < nA0; x++) stay |= has(ag[0][a1][0], x) && mostly(x, w); if (stay) { kinds |= 2; continue; } kinds |= 4; if (only < 0) fail("K (b)", a1, -1, -1); }
              if (kinds & 6) for (int h1 = 0; h1 < nH0; h1++) if (okH(0, h1) && emptyv(hg[0][h1])) fail("K (undecided)", h1, -1, -1);
              if (kinds & 4) { cR++; auto all = [&](int st) { auto g = grp(0, st); return g[1 - only] == 0; };
                for (int a1 = 0; a1 < nA0; a1++) { bool ok = false; for (int x = 0; x < nA0; x++) ok |= has(ag[0][a1][0], x) && all(x); if (!ok) fail("K (c)", a1, -1, -1); }
                for (int h1 = 0; h1 < nH0; h1++) if (okH(0, h1)) { bool ok = false; for (int x = 0; x < nH0; x++) ok |= has(hg[0][h1], x) && all(ofH(x)); if (!ok) fail("K (c, undecided)", h1, -1, -1); } } }
            // P and S: somebody stays undecided with n machines
            for (int h1 = 0; h1 < nH0; h1++) for (int h = 0; h < nH1; h++) { if (!okH(0, h1) || !okH(1, h) || !rel(ofH(h1), ofH(h))) continue; cP++;
                if (!emptyv(hg[1][h]) && emptyv(hg[0][h1])) fail("P", h1, h, -1);
                bool clash = !emptyv(ag[0][ofH(h1)][3]); for (int u = 0; u < 2; u++) for (int b = 0; b < nA0; b++) clash |= has(ag[0][ofH(h1)][1 << u], b) && mostly(b, 1 - u);
                for (int h2 = 0; h2 < nH1; h2++) if (has(hg[1][h], h2)) { cS++; bool ok = false; for (int g = 0; g < nH0 && !ok; g++) ok = has(hg[0][h1], g) && rel(ofH(g), ofH(h2)); if (!ok) { cS2++; if (!clash) fail("S", h1, h, h2); } } }
            // A: decisions with n machines
            for (int a1 = 0; a1 < nA0; a1++) for (int a = 0; a < nA1; a++) { if (!rel(a1, a)) continue; if (!emptyv(ag[1][a][3]) && emptyv(ag[0][a1][3])) fail("A (both)", a1, a, -1);
                for (int oc = 0; oc < 3; oc++) { bool clash = oc && !emptyv(ag[0][a1][3]); if (oc) for (int b = 0; b < nA0; b++) clash |= has(ag[0][a1][oc], b) && mostly(b, 2 - oc);
                    for (int a2 = 0; a2 < nA1; a2++) if (has(ag[1][a][oc], a2)) { cA++; bool ok = false; for (int g = 0; g < nA0 && !ok; g++) ok = has(ag[0][a1][oc], g) && rel(g, a2); if (!ok) { cA2++; if (!clash) fail(oc ? "A" : "I", a1, a, a2); } } } }
        }
        printf("  %s d=%d N=%d n=%d chain %s%s%s%s: %zu phases, %zu related pairs, S: %zu large outcomes (%zu by contradiction), A: %zu (%zu by contradiction), K: %zu (%zu resets)%s\n", fails ? "LEMMAS FAIL" : "lemmas hold", d, N, n, ch.c_str(), LEAD ? " lead" : "", TS ? " ts" : "", RAND ? " rand" : "", P.v.size(), cP, cS, cS2, cA, cA2, cK, cR, complete ? "" : " INCOMPLETE");
        return fails ? 1 : 0; }
    if (coverMode) {                                                               // every phase read from stdin must be matched or beaten by a kept one
        string line; size_t cnt = 0, miss = 0; while (getline(cin, line)) { if (line.find("I[") == string::npos) continue; cnt++; auto w = evalPhase(line); bool ok = false; for (auto& x : P.v) if (P.beats(x.w, 0, w, 0)) { ok = true; break; } if (!ok) { miss++; printf("  NOT COVERED: %s\n", line.c_str()); } }
        printf("  %zu phases checked, %zu not covered\n", cnt, miss); return miss ? 1 : 0; }
    // words of phases
    vector<Conf> C; vector<pair<int, int>> from; vector<char> dead; Conf c0;
    for (int k = 0; k < 2; k++) { c0.bad[k] = false; if (needAg[k]) { c0.A[k].assign(3 * W_[k].WA, 0); copy(W_[k].startA.begin(), W_[k].startA.end(), c0.A[k].begin()); } if (needHg[k]) c0.H[k] = W_[k].startH; }
    if (valid) for (int k = 0; k < 2; k++) { World& w = W_[k]; if (TS) { fprintf(stderr, "valid: not for ts\n"); return 2; } fill(c0.A[k].begin(), c0.A[k].end(), 0); auto setb = [&](int f, int st) { c0.A[k][f * w.WA + st / 64] |= 1ull << (st % 64); }; setb(1, 0); setb(2, S[k].m); }
    C.push_back(c0); from.push_back({-1, -1}); dead.push_back(0); unordered_set<u64> seen; size_t maxdepth = 0; vector<int> depth = {0}; int found = -1;
    auto goal = [&](const Conf& c) { if (query == "agree") return c.bad[1] && !c.bad[0]; if (query == "cons") return emptyv(c.H[0]) && !c.bad[0] && !emptyv(c.H[1]); if (query == "term") return emptyv(c.H[0]) && !emptyv(c.H[1]);
        return !c.bad[0] && emptyv(c.H[0]) && (c.bad[1] || !emptyv(c.H[1])); };
    auto hopeless = [&](const Conf& c) { if (needAg[0] && c.bad[0]) return true; if ((query == "cons" || query == "term") && emptyv(c.H[1])) return true; if (query == "all" && emptyv(c.H[1]) && !c.bad[1] && emptyv(c.A[1])) return true; return false; };
    for (size_t i = 0; i < C.size() && found < 0; i++) { if (dead[i]) continue; if (C.size() > cap) { complete = false; break; }
        for (size_t p = 0; p < P.v.size(); p++) { Conf c = stepWord(C[i], P.v[p].w); if (hopeless(c)) continue;
            vector<u64> fl; for (int k = 0; k < 2; k++) { fl.insert(fl.end(), c.A[k].begin(), c.A[k].end()); fl.insert(fl.end(), c.H[k].begin(), c.H[k].end()); fl.push_back(c.bad[k]); }
            if (!seen.insert(Pool::hash(fl, 0)).second) continue;
            bool dom = false; for (size_t j = 0; j < C.size() && !dom; j++) if (!dead[j] && better(C[j], c)) dom = true; if (dom) continue;
            for (size_t j = 0; j < C.size(); j++) if (!dead[j] && j != i && better(c, C[j])) dead[j] = 1;
            C.push_back(c); from.push_back({(int)i, (int)p}); dead.push_back(0); depth.push_back(depth[i] + 1); maxdepth = max(maxdepth, (size_t)depth.back());
            if (goal(c)) { found = C.size() - 1; break; } if (dead[i]) break; } }
    if (found >= 0) { printf("  COUNTEREXAMPLE (%s) d=%d N=%d n=%d chain %s%s%s%s:\n", valid ? "valid" : query.c_str(), d, N, n, ch.c_str(), LEAD ? " lead" : "", TS ? " ts" : "", RAND ? " rand" : ""); vector<int> w; for (int i = found; from[i].first >= 0; i = from[i].first) w.push_back(from[i].second); reverse(w.begin(), w.end()); for (int p : w) printf("    %s\n", P.v[p].s.c_str()); }
    else printf("  none: %s d=%d N=%d n=%d chain %s%s%s%s  (%zu phases, %zu word states, longest word %zu)%s\n", valid ? "valid" : query.c_str(), d, N, n, ch.c_str(), LEAD ? " lead" : "", TS ? " ts" : "", RAND ? " rand" : "", P.v.size(), C.size(), maxdepth, complete ? "" : "  INCOMPLETE");
    if (verbose) printf("  time %.1fs\n", el());
    return found >= 0 ? 1 : 0;
}
