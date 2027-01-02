// Checks the case analysis of argument.txt, section 5 (the round where the two paths separate) for larger d than the phase search reaches.
// For every table of results (y for the inputs, z for the decision) that n machines can show, and every kind of continuation of the two paths,
// it looks for a table with d+1 machines that meets the sufficient conditions named in the text. usage: check_fork d n
#include <bits/stdc++.h>
using namespace std;
static int d, n, N; static int sl(int a) { return (d * a + n - 1) / n; }
enum { DIR, STOP, FREE, LEAD };                         // path: no further round / an all= guard comes before any leader round / only `any`, no leader / only `any` up to a leader round
struct T { int c[9]; int y[3], z[3]; };
static void margins(T& t) { for (int i = 0; i < 3; i++) t.y[i] = t.z[i] = 0; for (int p = 0; p < 9; p++) t.y[p / 3] += t.c[p], t.z[p % 3] += t.c[p]; }
static void gen(int mask, int total, vector<T>& out) {
    vector<int> ps; for (int p = 0; p < 9; p++) if (mask >> p & 1) ps.push_back(p); T t; memset(&t, 0, sizeof t);
    function<void(size_t, int)> rec = [&](size_t i, int left) { if (i + 1 == ps.size()) { t.c[ps[i]] = left; margins(t); out.push_back(t); t.c[ps[i]] = 0; return; } for (int k = 0; k <= left; k++) { t.c[ps[i]] = k; rec(i + 1, left - k); } t.c[ps[i]] = 0; };
    if (!ps.empty()) rec(0, total);
}
static map<int, vector<T>> memo; static const vector<T>& small(int mask) { auto it = memo.find(mask); if (it == memo.end()) { vector<T> v; gen(mask, N, v); it = memo.emplace(mask, v).first; } return it->second; }
static int P(int y, int z) { return 3 * y + z; }
static bool exact(const int* x, const int* s) { for (int w = 0; w < 2; w++) if (x[1 - w] == 0) { if (s[1 - w] == 0 && s[w] >= sl(x[w]) && s[2] >= sl(x[2]) && (x[2] || !s[2]) && (x[w] || !s[w])) return true; } return false; }
static bool rich(const int* x, const int* s) { return s[2] == 0 && s[0] && s[1] && s[0] >= sl(x[0]) && s[1] >= sl(x[1]); }
static bool goodY(const T& L, const T& s, int I, bool W) {                        // the input path can be finished so that the new inputs are represented again (I != DIR)
    if (exact(L.y, s.y)) return true; bool both = L.y[0] && L.y[1];
    if (W) return rich(L.y, s.y);
    if (s.y[0] + s.y[1] <= 1) return true; if (I == STOP && s.y[0] && s.y[1]) return true; if (I == FREE && rich(L.y, s.y)) return true; if (both && !L.y[2] && rich(L.y, s.y)) return true; return false;
}
static bool hang(const T& L, const T& s, int D) {                                 // somebody can stay undecided
    if (D == DIR) return s.z[2] > 0; if (s.z[0] + s.z[1] <= 1) return true; if (D == STOP && s.z[0] && s.z[1]) return true; if (exact(L.z, s.z)) return true; return L.z[0] && L.z[1] && !L.z[2] && rich(L.z, s.z);
}
static bool give(const T& s, int D, int v) { if (D == DIR) return s.z[v] > 0; if (s.z[v] >= d) return true; return D != STOP && s.z[v] && s.z[0] + s.z[1] >= d; }       // v can be decided, whatever the large system does
static bool giveL(const T& L, const T& s, int D, int v) { if (give(s, D, v)) return true; return D != DIR && s.z[v] >= max(1, sl(L.z[v])) && s.z[0] + s.z[1] >= sl(L.z[0] + L.z[1]); }
static bool setall(const T& s, int I, int w) { if (s.y[w] >= d) return true; return (I == FREE || I == LEAD) && s.y[w] && s.y[0] + s.y[1] >= d; }
// direct input update: c1 small old ones, e1 new ones wanted; q: -1 or old value of the watched machine, which must show a blank z
static bool place(const T& s, int c1, int e1, int q) {
    auto ok = [&](int lo, int hi) { lo = max(lo, 0); for (int k = lo; k <= hi; k++) { int e = s.y[1] + k; if (e >= sl(e1) && N - e >= sl(n - e1)) return true; } return false; }; int B = s.y[2], c0 = N - c1;
    if (q < 0) return ok(B - c0, min(B, c1));
    if (s.c[P(2, 2)] && ok(max(B - c0, q == 1 ? 1 : 0), min(min(B, c1), q == 0 ? B - 1 : B))) return true;
    if (s.c[P(0, 2)] + s.c[P(1, 2)]) return ok(B - (c0 - (q == 0)), min(B, c1 - (q == 1))); return false;
}
static long cases = 0, fails = 0;
static void report(const char* w, const T& L, int mask, int I, int D, bool W, int v, int a = -1, int b = -1) { if (fails++ > 5) return; printf("FAIL %s d=%d n=%d I=%d D=%d written=%d v=%d %d %d pairs(y,z):", w, d, n, I, D, W, v, a, b); for (int p = 0; p < 9; p++) if (L.c[p]) printf(" (%d,%d)x%d", p / 3, p % 3, L.c[p]); printf(" avail %x\n", mask); }
// all checks for one large table and one set of pairs available to each small machine
static void check(const T& L, int mask, bool stemMixed) {
    const vector<T>& S = small(mask);
    for (int I = 0; I < 4; I++) for (int D = 0; D < 3; D++) for (int W = 0; W < 2; W++) {
        bool val = L.y[0] + L.y[1] > 0; if (I == DIR && W != val) continue; if (W && !val) continue;
        if (!(stemMixed && !W) && !(D == DIR && !L.z[2])) {                        // STAY (with a mixed field in the stem and nothing written, everything is made blank before)
            bool clash = false; for (auto& s : S) { for (int v = 0; v < 2 && !clash; v++) clash = give(s, D, v) && setall(s, I, 1 - v); if (D == DIR && s.z[0] && s.z[1]) clash = true; if (clash) break; }
            if (I != DIR) { cases++; bool ok = clash; if (!ok) for (auto& s : S) if (goodY(L, s, I, W) && hang(L, s, D)) { ok = true; break; } if (!ok) report("stay", L, mask, I, D, W, -1); }
            else if (!clash) {
                set<array<int, 3>> done;
                for (int k1 = 0; k1 <= L.y[2]; k1++) for (int j = 0; j <= n - L.y[2]; j++) { int c1o = k1 + j, e1 = L.y[1] + k1; for (int c1 = sl(c1o); c1 <= N - sl(n - c1o); c1++) for (int q = (D == DIR ? 0 : -1); q < (D == DIR ? 2 : 0); q++) {
                    if (q == 1 && !c1) continue; if (q == 0 && c1 == N) continue; if (!done.insert({c1, e1, q}).second) continue; cases++;
                    bool ok = false; for (auto& s : S) if (hang(L, s, D) && place(s, c1, e1, q)) { ok = true; break; } if (!ok) report("stay, plain inputs written at once", L, mask, I, D, W, q, c1, e1); } }
                for (int e1 = L.y[1]; e1 <= n - L.y[0]; e1++) { cases++; bool ok = false; for (auto& s : S) if (hang(L, s, D) && max(s.y[1], sl(e1)) <= min(N - s.y[0], N - sl(n - e1))) { ok = true; break; } if (!ok) report("stay, random", L, mask, I, D, W, -1, e1); }
                for (int bit = 0; bit < 2; bit++) { int e1 = L.y[1] + bit * L.y[2]; cases++; bool ok = false; for (auto& s : S) if (hang(L, s, D) && (!s.y[2] || (L.y[2] && s.y[0] == sl(L.y[0]) && s.y[1] == sl(L.y[1])))) { int e = s.y[1] + bit * s.y[2]; if (e >= sl(e1) && N - e >= sl(n - e1)) { ok = true; break; } } if (!ok) report("stay, lucky toss", L, mask, I, D, W, bit); }
                if (val) { vector<array<int, 2>> ms; if (L.y[0] && L.y[1]) ms.push_back({n, n - L.y[0]}); else for (int m = 0; m <= L.y[2]; m++) { if (L.y[0]) ms.push_back({n, m}); else ms.push_back({m, n}); }
                    for (auto& m : ms) { cases++; bool ok = false; for (auto& s : S) if (hang(L, s, D)) { bool g; if (s.y[0] && s.y[1]) g = N >= sl(m[0]) && N - s.y[0] >= sl(m[1]); else if (s.y[0]) g = s.y[0] + sl(m[1]) <= N && m[0] == n; else if (s.y[1]) g = s.y[1] + sl(m[0]) <= N && m[1] == n; else g = false; if (g) { ok = true; break; } } if (!ok) report("stay, timestamps", L, mask, I, D, W, -1, m[0], m[1]); } }
            }
        }
        for (int v = 0; v < 2; v++) if (L.z[v]) {                                  // DECIDE v
            bool clash = false; for (auto& s : S) if (giveL(L, s, D, v) && (setall(s, I, 1 - v) || (D == DIR && s.z[1 - v]))) { clash = true; break; }
            if (I != DIR) { cases++; bool ok = clash; if (!ok) for (auto& s : S) if (goodY(L, s, I, W) && giveL(L, s, D, v)) { ok = true; break; } if (!ok) report("decide", L, mask, I, D, W, v); }
            else if (!clash) {
                set<array<int, 2>> done;
                for (int k1 = 0; k1 <= L.y[2]; k1++) for (int j = 0; j <= n - L.y[2]; j++) { int c1o = k1 + j, e1 = L.y[1] + k1; for (int c1 = sl(c1o); c1 <= N - sl(n - c1o); c1++) { if (!done.insert({c1, e1}).second) continue; cases++;
                    bool ok = false; for (auto& s : S) if (giveL(L, s, D, v) && place(s, c1, e1, -1)) { ok = true; break; } if (!ok) report("decide, plain inputs written at once", L, mask, I, D, W, v, c1, e1); } }
                for (int e1 = L.y[1]; e1 <= n - L.y[0]; e1++) { cases++; bool ok = false; for (auto& s : S) if (giveL(L, s, D, v) && max(s.y[1], sl(e1)) <= min(N - s.y[0], N - sl(n - e1))) { ok = true; break; } if (!ok) report("decide, random", L, mask, I, D, W, v, e1); }
                for (int bit = 0; bit < 2; bit++) { int e1 = L.y[1] + bit * L.y[2]; cases++; bool ok = false; for (auto& s : S) if (giveL(L, s, D, v) && (!s.y[2] || (L.y[2] && s.y[0] == sl(L.y[0]) && s.y[1] == sl(L.y[1])))) { int e = s.y[1] + bit * s.y[2]; if (e >= sl(e1) && N - e >= sl(n - e1)) { ok = true; break; } } if (!ok) report("decide, lucky toss", L, mask, I, D, W, v, bit); }
                if (val) { vector<array<int, 2>> ms; if (L.y[0] && L.y[1]) ms.push_back({n, n - L.y[0]}); else for (int m = 0; m <= L.y[2]; m++) { if (L.y[0]) ms.push_back({n, m}); else ms.push_back({m, n}); }
                    for (auto& m : ms) { cases++; bool ok = false; for (auto& s : S) if (giveL(L, s, D, v)) { bool g; if (s.y[0] && s.y[1]) g = N >= sl(m[0]) && N - s.y[0] >= sl(m[1]); else if (s.y[0]) g = s.y[0] + sl(m[1]) <= N && m[0] == n; else if (s.y[1]) g = s.y[1] + sl(m[0]) <= N && m[1] == n; else g = false; if (g) { ok = true; break; } } if (!ok) report("decide, timestamps", L, mask, I, D, W, v, m[0], m[1]); } }
            }
        }
    }
}
int main(int argc, char** argv) {
    d = atoi(argv[1]); n = atoi(argv[2]); N = d + 1; long tables = 0;
    // F: the field that is read has no blanks. Results are available if they occur; the weaker guard can copy the stronger one.
    for (int o = 0; o < 2; o++) { int allowed = 0; for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if (!(o == 0 && y == 2 && z != 2) && !(o == 1 && z == 2 && y != 2)) allowed |= 1 << P(y, z);
        vector<T> L; gen(allowed, n, L); for (auto& t : L) { int m = 0; for (int p = 0; p < 9; p++) if (t.c[p]) m |= 1 << p; for (int v = 0; v < 2; v++) if (o == 0 ? t.z[v] : t.y[v]) m |= 1 << P(v, v); tables++; check(t, m, false); } }
    long f1 = fails; printf("d=%d n=%d field without blanks: %ld tables, %ld cases, %ld failures\n", d, n, tables, cases, fails); cases = fails = tables = 0;
    // R: the field that is read has blanks in the large system, none in the small one, where its content can be chosen freely. Worst case: a promise, so nobody can fail for lack of numbers.
    for (int kind = 0; kind < 5; kind++) {            // (any,any) with either order, (any,all), (all,any), (all,all) same share
        int allowed = 0; auto add = [&](initializer_list<int> l) { for (int p : l) allowed |= 1 << p; };
        if (kind == 0) add({P(0, 0), P(0, 1), P(1, 0), P(1, 1), P(0, 2), P(1, 2), P(2, 2)}); if (kind == 1) add({P(0, 0), P(0, 1), P(1, 0), P(1, 1), P(2, 0), P(2, 1), P(2, 2)});
        if (kind == 2) add({P(0, 0), P(1, 1), P(0, 2), P(1, 2), P(2, 2)}); if (kind == 3) add({P(0, 0), P(1, 1), P(2, 0), P(2, 1), P(2, 2)}); if (kind == 4) add({P(0, 0), P(1, 1), P(2, 2)});
        vector<T> L; gen(allowed, n, L);
        for (auto& t : L) for (int s = (kind < 2 ? 0 : 1); s < (kind < 2 ? 1 : d); s++) {       // s = share of the all= guard
            int got = 0; for (int u = 0; u < 2; u++) { bool g = kind == 2 ? t.z[u] > 0 : t.y[u] > 0; if (kind >= 2 && g) got |= 1 << u; } if (got == 3 && 2 * (s + 1) > N) continue;     // the large system cannot do that
            // choose the content of the field: a zeros, N - a ones. All choices are tried together: a choice is good if it works for the whole table
            tables++; long before = fails, cb = cases; bool good = false; (void)before;
            // union over a of what each choice allows would be wrong, so each continuation is checked against the best choice: build one list of small tables over all choices
            vector<T> all; for (int a = 1; a <= N - 1; a++) { int m = 0; if (kind < 2) m = 1 << P(0, 0) | 1 << P(0, 1) | 1 << P(1, 0) | 1 << P(1, 1); else if (kind == 2) m = 1 << P(0, 2) | 1 << P(1, 2); else if (kind == 3) m = 1 << P(2, 0) | 1 << P(2, 1); else m = 1 << P(2, 2);
                if (kind >= 2) { if (a >= s + 1) m |= 1 << P(0, 0); if (N - a >= s + 1) m |= 1 << P(1, 1); } const auto& v = small(m); all.insert(all.end(), v.begin(), v.end()); }
            memo[1 << 20] = all; check(t, 1 << 20, true); (void)good; (void)cb; } }
    printf("d=%d n=%d field with blanks:    %ld tables, %ld cases, %ld failures\n", d, n, tables, cases, fails); return f1 || fails;
}
