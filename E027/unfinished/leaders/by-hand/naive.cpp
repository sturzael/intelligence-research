// Machine-by-machine simulator of the full language, independent of search.cpp: every heard set of every machine, every leader, explicit round times.
// Input (numbers): d n mode(0 plain,1 ts,2 rand) tieany  lt-table((d+1)^2 bits as string or -)  then words: W phases; each phase: R rounds; each round:
//   send cp(0 all,1 cast,2 conv) hear(-1..) same ls lucky U  then U times: field need pred(0 any,1 min,2 smor,3 all,4 maxts)     fields: 0 inp, 1 dec, 2.. others
// Output per word: disagree hang
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct Up { int f, need, pred; }; struct Ro { int send, cp, hear, same, ls, lucky; vector<Up> u; }; typedef vector<Ro> Ph;
static int d, n, mode, tieany; static string lt; static long budget = 20000000, left_; struct Slow {};      // words that need more than budget steps are skipped (printed as ? ?)
struct Cf { array<signed char, 48> x; bool operator==(const Cf& o) const { return x == o.x; } bool operator<(const Cf& o) const { return x < o.x; } };      // x[f * n + q]: -1 blank, 0, 1. Field 0 holds the input value
struct St { array<signed char, 8> v, t; bool operator<(const St& o) const { return tie(v, t) < tie(o.v, o.t); } };                                              // inputs with time ranks
static int ceilslot(int c) { return (d * c + n - 1) / n; }
// set of values allowed by a guard, as a mask (bit 0, bit 1); 0 = update fails
static int allowed(const Up& g, const vector<pair<int, int>>& msgs) {                                                                                         // msgs (time, value)
    if (!(g.need * n < d * (int)msgs.size())) return 0; int c[2] = {0, 0}; for (auto& m : msgs) c[m.second]++;
    switch (g.pred) { case 0: return (c[0] > 0) | (c[1] > 0) << 1; case 1: return c[0] ? 1 : 2; case 2: return c[1] > c[0] ? 2 : 1; case 3: return c[0] && c[1] ? 0 : c[0] ? 1 : 2;
        case 4: { int T = -1; for (auto& m : msgs) T = max(T, m.first); int s = 0; for (auto& m : msgs) if (m.first == T) s |= 1 << m.second; return tieany ? s : s & 1 ? 1 : 2; } } abort(); }
struct Full { St in; Cf c; bool operator<(const Full& o) const { if (in < o.in) return true; if (o.in < in) return false; return c < o.c; } };
static St canon(St s) { vector<int> ts; for (int q = 0; q < n; q++) ts.push_back(s.t[q]); sort(ts.begin(), ts.end()); ts.erase(unique(ts.begin(), ts.end()), ts.end()); for (int q = 0; q < n; q++) s.t[q] = lower_bound(ts.begin(), ts.end(), s.t[q]) - ts.begin(); return s; }
static set<pair<St, vector<signed char>>> phase(const Ph& ph, const St& s0) {
    set<pair<St, vector<signed char>>> res; bool lead = false; for (auto& r : ph) lead |= r.cp != 0;
    for (int ldr = 0; ldr < (lead ? n : 1); ldr++) {
        Full f0; f0.in = s0; f0.c.x.fill(-1); set<Full> cur = {f0};
        for (size_t k = 0; k < ph.size(); k++) {
            const Ro& r = ph[k]; set<Full> nxt; vector<char> live(8, 0); for (size_t j = k + 1; j < ph.size(); j++) live[ph[j].send] = 1;                       // fields that are never sent again are erased
            for (auto& f : cur) {
                auto val = [&](int q) { return r.send == 0 ? (int)f.in.v[q] : (int)f.c.x[r.send * n + q]; };
                auto tiles = [&](int p, int S) {                                                                                                                       // mask over joint updates: digit = value or 2 for failed
                    int U = r.u.size(); vector<pair<int, int>> msgs; if (r.cp == 2 && p != ldr) { return U == 2 ? 1 << 8 : 1 << 2; }
                    for (int q = 0; q < n; q++) if (S >> q & 1) if (r.cp != 1 || q == ldr) if (val(q) >= 0) msgs.push_back({r.send == 0 && mode == 1 ? f.in.t[q] : 0, val(q)});
                    int a = allowed(r.u[0], msgs), b = U == 2 ? allowed(r.u[1], msgs) : 0, m = 0; if (!a) a = 4; if (!b) b = 4; if (U == 1) return a; for (int i = 0; i < 3; i++) if (a >> i & 1) for (int j = 0; j < 3; j++) if (b >> j & 1) m |= 1 << (3 * i + j); return m; };
                auto ok = [&](int p, int S) { if (r.cp == 0 && r.hear >= 0) return r.hear * n < d * __builtin_popcount(S); if (r.cp == 2 && r.hear >= 0 && p == ldr) return r.hear * n < d * __builtin_popcount(S); if (r.cp == 1 && r.ls) return (S >> ldr & 1) == 1; return true; };
                set<vector<int>> menus; vector<int> un(n, 0);
                for (int S = 0; S < 1 << n; S++) { if (r.same) { bool g = true; for (int p = 0; p < n; p++) g &= ok(p, S); if (!g) continue; vector<int> m(n); for (int p = 0; p < n; p++) m[p] = tiles(p, S); menus.insert(m); } else for (int p = 0; p < n; p++) if (ok(p, S)) un[p] |= tiles(p, S); }
                if (!r.same) menus.insert(un);
                for (auto& m : menus) {
                    vector<int> pick(n, 0); bool dead = false; for (int p = 0; p < n; p++) { if (!m[p]) dead = true; else pick[p] = __builtin_ctz(m[p]); } if (dead) continue;
                    while (true) {
                        if (--left_ < 0) throw Slow();
                        vector<Full> outs(1, f); int U = r.u.size();
                        for (int j = 0; j < U; j++) {
                            vector<int> u(n); int c[2] = {0, 0}; for (int p = 0; p < n; p++) { u[p] = U == 2 ? (j ? pick[p] % 3 : pick[p] / 3) : pick[p]; if (u[p] < 2) c[u[p]]++; }
                            int fl = r.u[j].f; if (fl != 0) { for (auto& o : outs) for (int p = 0; p < n; p++) o.c.x[fl * n + p] = u[p] == 2 ? -1 : u[p]; continue; }
                            vector<Full> o2;
                            for (auto& o : outs) {
                                if (mode != 2) { Full q = o; for (int p = 0; p < n; p++) if (u[p] < 2) { q.in.v[p] = u[p]; q.in.t[p] = 100; } o2.push_back(q); continue; }
                                int bit = lt == "-" ? (c[0] ? 0 : 1) : lt[ceilslot(c[0]) * (d + 1) + ceilslot(c[1])] - '0';
                                for (int z = 0; z < 1 << n; z++) { bool g = true; for (int p = 0; p < n; p++) { int b = z >> p & 1; if (u[p] < 2 ? b != u[p] : r.lucky && b != bit) { g = false; break; } } if (!g) continue; Full q = o; for (int p = 0; p < n; p++) q.in.v[p] = z >> p & 1; o2.push_back(q); }
                            }
                            outs = o2;
                        }
                        for (auto& o : outs) { for (int g = 2; g < 8 && g * n + n <= 48; g++) if (!live[g]) for (int p = 0; p < n; p++) o.c.x[g * n + p] = -1; nxt.insert(o); }
                        int p = 0; for (; p < n; p++) { int rest = m[p] >> (pick[p] + 1); if (rest) { pick[p] += 1 + __builtin_ctz(rest); break; } pick[p] = __builtin_ctz(m[p]); } if (p == n) break;
                    }
                }
            }
            cur = nxt;
        }
        for (auto& f : cur) { vector<signed char> dec(n); for (int p = 0; p < n; p++) dec[p] = f.c.x[n + p]; res.insert({canon(f.in), dec}); }
    }
    return res;
}
int main(int argc, char** argv) {
    cin >> d >> n >> mode >> tieany >> lt; int W; if (argc > 1) budget = atol(argv[1]);
    while (cin >> W) {
        vector<Ph> w(W); for (auto& ph : w) { int R; cin >> R; ph.resize(R); for (auto& r : ph) { int U; cin >> r.send >> r.cp >> r.hear >> r.same >> r.ls >> r.lucky >> U; r.u.resize(U); for (auto& u : r.u) cin >> u.f >> u.need >> u.pred; } }
        set<pair<St, int>> ag; set<St> hg; for (int z = 0; z < 1 << n; z++) { St s; s.v.fill(0); s.t.fill(0); for (int p = 0; p < n; p++) s.v[p] = z >> p & 1; ag.insert({s, 0}); hg.insert(s); }
        bool bad = false; left_ = budget;
        try { for (auto& ph : w) {
            map<St, set<pair<St, vector<signed char>>>> memo; auto go = [&](const St& s) -> auto& { auto it = memo.find(s); if (it == memo.end()) it = memo.emplace(s, phase(ph, s)).first; return it->second; };
            set<pair<St, int>> a2; if (!bad) for (auto& sf : ag) for (auto& r : go(sf.first)) { int f = sf.second; for (int p = 0; p < n; p++) if (r.second[p] >= 0) f |= 1 << r.second[p]; if (f == 3) bad = true; else a2.insert({r.first, f}); } ag = a2;
            set<St> h2; for (auto& s : hg) for (auto& r : go(s)) if (r.second[0] < 0) h2.insert(r.first); hg = h2;                                                       // machine 0 is the watched one
        } } catch (Slow&) { printf("? ?\n"); fflush(stdout); continue; }
        printf("%d %d\n", (int)bad, (int)!hg.empty()); fflush(stdout);
    }
}
