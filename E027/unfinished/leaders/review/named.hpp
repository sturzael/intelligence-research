// Simulator for Leaders.lean with real, named machines. Written from the definitions in Leaders.lean and Model.lean, nothing taken over from the older programs.
// Machine 0 of the arrays is the leader. Every source (inputs, times) is listed with every kind of leader, and every machine is watched, so no generality is lost.
// The only shortcuts: (1) all machines but the leader have the same choices in a round (they may hear any allowed set), so the results of a round are products of
// menus; (2) inputs are listed up to renaming the machines other than the leader. Both are checked against lit.py, which has no shortcut.
#include <bits/stdc++.h>
#include <fstream>
using namespace std;
typedef unsigned long long u64; typedef unsigned short u16; typedef unsigned char u8;

static int d = 2; static bool ST = false, R7 = true, SOFT = false, R6 = true;
struct Link { int way, hear, same, lead; };                 // way 0 all, 1 cast, 2 conv. hear -1: no promise
struct Guard { int k, pred; };                              // pred 0 any, 1 min, 2 most, 3 all
static int need(Guard g) { return g.pred == 2 ? 2 * g.k : g.k; }
static bool allows(int n, Guard g, const int* h, int v) {
    if (!(need(g) * n < d * (h[0] + h[1]))) return false;
    if (g.pred == 0) return 0 < h[v];
    if (g.pred == 3) return h[1 - v] == 0;
    if (g.pred == 1) return v ? h[0] == 0 : 0 < h[0];
    return v ? h[0] < h[1] : h[1] <= h[0];
}
static int gives(int n, Guard g, const int* h) { int m = 0; for (int v = 0; v < 2; v++) if (allows(n, g, h, v)) m |= 1 << v; return m ? m : 4; }   // bits: 0, 1, blank
static bool le(Guard a, Guard b) { return need(a) <= need(b) && (a.pred == 0 || a.pred == b.pred || b.pred == 3); }
static bool linkFits(bool on, Link k, Guard g) {
    int s = need(g);
    if (!(s < d) || (s == 0 && g.pred != 0) || ((g.pred == 1 || g.pred == 2) && !on)) return false;
    if (k.hear >= 0 && !(k.hear < d && (s == 0 || s == k.hear))) return false;
    if (k.way == 1 && !(s == 0 && k.hear < 0)) return false;
    if (k.lead && k.way != 1) return false;
    if (ST && on && g.pred != 0) return false;
    return true;
}
static string ps(Link k) { const char* w[] = {"all", "cast", "conv"}; return string("('") + w[k.way] + "'," + (k.hear < 0 ? "None" : to_string(k.hear)) + "," + (k.same ? "True" : "False") + "," + (k.lead ? "True" : "False") + ")"; }
static string ps(Guard g) { const char* w[] = {"any", "min", "most", "all"}; return "(" + to_string(g.k) + ",'" + w[g.pred] + "')"; }
struct Rnd { Link k; Guard g; }; struct Jnt { Link k; Guard g, h; };
static string ps(const Rnd& r) { return "(" + ps(r.k) + "," + ps(r.g) + ")"; }
typedef vector<Rnd> Ln;
static string ps(const Ln& l) { string s = "["; for (size_t i = 0; i < l.size(); i++) s += (i ? "," : "") + ps(l[i]); return s + "]"; }

typedef vector<u64> Bits;
#define EACHBIT(b, W, var) for (int _w = 0; _w < (int)(W); _w++) for (u64 _b = (b)[_w]; _b; _b &= _b - 1) if (int var = _w * 64 + __builtin_ctzll(_b); true)
static inline void setb(u64* b, int i) { b[i >> 6] |= 1ull << (i & 63); }
static inline bool getb(const u64* b, int i) { return b[i >> 6] >> (i & 63) & 1; }

// info bits of a decision field c: 0..3 = exactly the values {}, {0}, {1}, {0,1} are decided; 4, 5 = everybody decides 0, 1; 6+p = machine p decides nothing
enum { ALL0 = 4, ALL1 = 5, UP = 6 };

struct Sys {
    int n, T, WT; bool full = false;
    vector<vector<int>> dig; vector<int> M0, M1; vector<u16> cinfo;
    struct Src { vector<int> a, t; }; vector<Src> src;                    // all inputs with times, machine 0 leads, up to renaming the others
    int nS = 0, nM = 0; map<vector<int>, int> ids, idm; vector<vector<int>> keyS, keyM; vector<int> sst; vector<vector<int>> smk; vector<int> unm;
    vector<array<int, 2>> mv;                                             // state -> largest group with latest value 0, 1 (stamped), or how many hold 0, 1
    vector<int> own;                                                      // marked state -> value of the marked machine
    vector<int> NC, NCM; int W0, W1;
    vector<vector<int>> rd;                                               // stamped: source, heard set -> latest value or -1

    static vector<int> keyOf(const vector<int>& a, const vector<int>& t) {
        set<int> ts(t.begin(), t.end()); vector<int> k;
        for (int x : ts) { int c[2] = {0, 0}; for (size_t p = 0; p < a.size(); p++) if (t[p] == x) c[a[p]]++; k.push_back(c[0]); k.push_back(c[1]); }
        return k;
    }
    static vector<int> keyMk(const vector<int>& a, const vector<int>& t, int p) { auto k = keyOf(a, t); set<int> ts(t.begin(), t.end()); k.push_back(distance(ts.begin(), ts.find(t[p]))); k.push_back(a[p]); return k; }
    static bool isLatest(const vector<int>& a, const vector<int>& t, int S, int v) {
        int n = a.size();
        for (int q = 0; q < n; q++) if (S >> q & 1 && a[q] == v) { bool ok = true; for (int r = 0; r < n && ok; r++) if (S >> r & 1) ok = t[r] < t[q] || (t[r] == t[q] && (v == 0 || a[r] == 1)); if (ok) return true; }
        return false;
    }
    void addSource(const vector<int>& a, const vector<int>& t) {
        // all kinds of leader
        for (int p = 0; p < n; p++) {
            auto km = keyMk(a, t, p); if (idm.count(km)) continue;
            auto ks = keyOf(a, t); if (!ids.count(ks)) { ids[ks] = nS++; keyS.push_back(ks); }
            idm[km] = nM++; keyM.push_back(km); own.push_back(a[p]); unm.push_back(ids[ks]);
            Src s; s.a = a; s.t = t; swap(s.a[0], s.a[p]); swap(s.t[0], s.t[p]); src.push_back(s);
        }
    }
    void init(int nn, bool fl) {
        n = nn; full = fl; T = 1; for (int i = 0; i < n; i++) T *= 3; WT = (T + 63) / 64;
        dig.resize(T); M0.assign(T, 0); M1.assign(T, 0); cinfo.assign(T, 0);
        for (int c = 0; c < T; c++) {
            int x = c; for (int p = 0; p < n; p++) { dig[c].push_back(x % 3); if (x % 3 == 0) M0[c] |= 1 << p; if (x % 3 == 1) M1[c] |= 1 << p; x /= 3; }
            int dl = (M0[c] ? 1 : 0) | (M1[c] ? 2 : 0), m = 1 << dl; if (M0[c] == (1 << n) - 1) m |= 1 << ALL0; if (M1[c] == (1 << n) - 1) m |= 1 << ALL1;
            for (int p = 0; p < n; p++) if (dig[c][p] == 2) m |= 1 << (UP + p);
            cinfo[c] = m;
        }
        if (!ST) { for (int m = 0; m <= n; m++) { vector<int> a(n, 0), t(n, 0); for (int p = 0; p < m; p++) a[p] = 1; addSource(a, t); } }
        else {
            vector<int> a, t;
            function<void(int)> rec = [&](int lev) {
                int left = n - a.size(); if (!left) { addSource(a, t); return; }
                for (int c0 = 0; c0 <= left; c0++) for (int c1 = 0; c0 + c1 <= left; c1++) if (c0 + c1) {
                    for (int i = 0; i < c0; i++) { a.push_back(0); t.push_back(lev); } for (int i = 0; i < c1; i++) { a.push_back(1); t.push_back(lev); }
                    rec(lev + 1); a.resize(a.size() - c0 - c1); t.resize(a.size());
                }
            };
            rec(0);
        }
        mv.resize(nS); sst.resize(src.size()); smk.resize(src.size());
        for (size_t s = 0; s < src.size(); s++) {
            auto& a = src[s].a; auto& t = src[s].t; sst[s] = ids.at(keyOf(a, t)); for (int p = 0; p < n; p++) smk[s].push_back(idm.at(keyMk(a, t, p)));
            int m[2] = {0, 0};
            if (!ST) { for (int p = 0; p < n; p++) m[a[p]]++; }
            else { rd.emplace_back(1 << n, -1); for (int S = 1; S < 1 << n; S++) for (int v = 0; v < 2; v++) if (isLatest(a, t, S, v)) { m[v] = max(m[v], __builtin_popcount(S)); rd[s][S] = v; } }
            mv[sst[s]] = {m[0], m[1]};
        }
        W0 = (nS + 63) / 64; W1 = (nM + 63) / 64;
        NC.resize(src.size() * T); if (full) NCM.resize(src.size() * T * n);
        for (size_t s = 0; s < src.size(); s++) for (int c = 0; c < T; c++) {
            vector<int> a = src[s].a, t = src[s].t; for (int p = 0; p < n; p++) if (dig[c][p] < 2) { a[p] = dig[c][p]; if (ST) t[p] = 1000; }
            NC[s * T + c] = ids.at(keyOf(a, t)); if (full) for (int p = 0; p < n; p++) NCM[(s * T + c) * n + p] = idm.at(keyMk(a, t, p));
        }
        makeProd();
    }
    // zeros and ones that count for somebody who hears S, when an ephemeral field x or the inputs of source s are sent
    void hx(int x, int S, int* h) const { h[0] = __builtin_popcount(S & M0[x]); h[1] = __builtin_popcount(S & M1[x]); }
    void hs(int s, int S, int* h) const {
        if (!ST) { h[0] = h[1] = 0; for (int p = 0; p < n; p++) if (S >> p & 1) h[src[s].a[p]]++; return; }
        h[0] = h[1] = 0; if (rd[s][S] >= 0) h[rd[s][S]] = __builtin_popcount(S);
    }
    // Results of a round: a list of pairs (menu of the leader, menu of each other machine). Menus are bit masks of (y, z), bit 3 y + z. For one field z is always blank.
    vector<pair<int, int>> entries(bool inp, int x, Link k, Guard g, const Guard* hh) const {
        vector<int> ms; int un = 0;
        for (int S = 0; S < 1 << n; S++) {
            if (k.hear >= 0 && !(k.hear * n < d * __builtin_popcount(S))) continue;
            if (k.lead && !(S & 1)) continue;
            int c = k.way == 1 ? S & 1 : S, h[2]; if (inp) hs(x, c, h); else hx(x, c, h);
            int a = gives(n, g, h), b = hh ? gives(n, *hh, h) : 4, m = 0;
            for (int i = 0; i < 3; i++) if (a >> i & 1) for (int j = 0; j < 3; j++) if (b >> j & 1) m |= 1 << (3 * i + j);
            ms.push_back(m); un |= m;
        }
        vector<pair<int, int>> r; const int bb = 1 << 8;
        if (k.way == 2) r.push_back({un, bb});
        else if (!k.same) r.push_back({un, un});
        else { sort(ms.begin(), ms.end()); ms.erase(unique(ms.begin(), ms.end()), ms.end()); for (int m : ms) r.push_back({m, m}); }
        // drop a pair that is contained in another one
        vector<pair<int, int>> q; for (auto& e : r) { bool sub = false; for (auto& f : r) if (&f != &e && (e.first & ~f.first) == 0 && (e.second & ~f.second) == 0 && f != e) sub = true; if (!sub) q.push_back(e); }
        return q;
    }
    static int yOf(int m9) { int r = 0; for (int i = 0; i < 3; i++) if (m9 >> (3 * i) & 7) r |= 1 << i; return r; }
    vector<Bits> prod;                                                    // prod[ml * 8 + mo] = all fields with the leader's entry in ml, the others' in mo
    void makeProd() {
        prod.assign(64, Bits(WT, 0));
        for (int l = 1; l < 8; l++) for (int o = 1; o < 8; o++) for (int c = 0; c < T; c++) { bool ok = l >> dig[c][0] & 1; for (int p = 1; p < n && ok; p++) ok = o >> dig[c][p] & 1; if (ok) setb(&prod[l * 8 + o][0], c); }
    }
};
static Sys S[2];                                                          // S[0] = the small system, S[1] = the other one

static vector<Guard> allGuards() { vector<Guard> g; for (int k = 0; k < d; k++) g.push_back({k, 0}); for (int k = 1; k < d; k++) g.push_back({k, 1}); for (int k = 1; 2 * k < d; k++) g.push_back({k, 2}); for (int k = 1; k < d; k++) g.push_back({k, 3}); return g; }
static vector<Link> allLinks(bool lead) {
    vector<Link> r; for (int s = 0; s < 2; s++) for (int h = -1; h < d; h++) r.push_back({0, h, s, 0});
    if (lead) { for (int s = 0; s < 2; s++) for (int l = 0; l < 2; l++) r.push_back({1, -1, s, l}); for (int h = -1; h < d; h++) r.push_back({2, h, 0, 0}); }
    return r;
}
// the largest sets of guards that can be put in order
static vector<vector<Guard>> chains() {
    auto G = allGuards(); int m = G.size(); vector<int> good;
    if (ST) { vector<Guard> H; for (auto g : G) if (g.pred == 0 || g.pred == 3) H.push_back(g); G = H; m = G.size(); }
    for (int s = 1; s < 1 << m; s++) { bool ok = true; for (int i = 0; i < m && ok; i++) if (s >> i & 1) for (int j = 0; j < m && ok; j++) if (s >> j & 1) ok = le(G[i], G[j]) || le(G[j], G[i]); if (ok) good.push_back(s); }
    vector<vector<Guard>> r; for (int s : good) { bool mx = true; for (int t : good) if (t != s && (s & t) == s) mx = false; if (mx) { vector<Guard> c; for (int i = 0; i < m; i++) if (s >> i & 1) c.push_back(G[i]); r.push_back(c); } }
    return r;
}
