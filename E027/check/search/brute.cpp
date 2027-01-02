// A second, independent evaluator: machine by machine, heard set by heard set, like ../naive.py but compiled. It shares no code with core.hpp.
// Same input and output format as evaltool, so the two outputs can be compared line by line.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long ull;
struct R1 { int hear, same, need, pred; };
struct Ph { vector<R1> stem; int kind; int f[6]; vector<R1> a, b; };
int d, n, V3, I2;                                 // V3 = 3^n fields (digit 0, 1, or 2 for nothing), I2 = 2^n inputs
vector<vector<int>> dig;                          // digits of each field

// Guard.allows, word for word: pred 0 any, 1 min, 2 most, 3 all
bool allows(int need, int pred, int h0, int h1, int v) {
  if (!(need * n < d * (h0 + h1))) return false;
  int hv = v ? h1 : h0, ho = v ? h0 : h1;
  switch (pred) { case 0: return 0 < hv; case 3: return ho == 0; case 1: return v ? h0 == 0 : 0 < h0; default: return v ? h0 < h1 : h1 <= h0; }
}
int menu(int need, int pred, int h0, int h1) { int m = 0; for (int v = 0; v < 2; v++) if (allows(need, pred, h0, h1, v)) m |= 1 << v; return m ? m : 4; }

// all results of one round that fills one field
map<vector<int>, vector<vector<int>>> memo;
const vector<int>& round1(const R1& r, int x) {
  auto& M = memo[{r.hear, r.same, r.need, r.pred}]; if (M.empty()) M.resize(V3);
  auto& out = M[x]; if (!out.empty()) return out;
  set<int> menus; int un = 0;
  for (int S = 0; S < 1 << n; S++) { int sz = __builtin_popcount(S); if (r.hear >= 0 && !(r.hear * n < d * sz)) continue;
    int h[3] = {0, 0, 0}; for (int q = 0; q < n; q++) if (S >> q & 1) h[dig[x][q]]++;
    int m = menu(r.need, r.pred, h[0], h[1]); menus.insert(m); un |= m; }
  if (!r.same) menus = {un};
  for (int y = 0; y < V3; y++) { bool ok = false; for (int m : menus) { bool all = true; for (int p = 0; p < n; p++) if (!(m >> dig[y][p] & 1)) all = false; ok |= all; } if (ok) out.push_back(y); }
  return out;
}
vector<int> path(const vector<R1>& P, int x) { set<int> cur{x}; for (auto& r : P) { set<int> nx; for (int z : cur) for (int y : round1(r, z)) nx.insert(y); cur = nx; } return {cur.begin(), cur.end()}; }

// all pairs of fields one fork round can fill, for one sent field x
vector<pair<int, int>> forkOf(const int* f, int x) {
  set<int> menus; int un = 0;
  for (int S = 0; S < 1 << n; S++) { int sz = __builtin_popcount(S); if (f[0] >= 0 && !(f[0] * n < d * sz)) continue;
    int h[3] = {0, 0, 0}; for (int q = 0; q < n; q++) if (S >> q & 1) h[dig[x][q]]++;
    int g = menu(f[2], f[3], h[0], h[1]), k = menu(f[4], f[5], h[0], h[1]), m = 0;
    for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) if ((g >> y & 1) && (k >> z & 1)) m |= 1 << (3 * y + z);
    menus.insert(m); un |= m; }
  if (!f[1]) menus = {un};
  vector<char> seen((size_t)V3 * V3, 0); vector<pair<int, int>> out;
  for (int m : menus) { vector<int> opt; for (int i = 0; i < 9; i++) if (m >> i & 1) opt.push_back(i);
    vector<pair<int, int>> cur{{0, 0}}; for (int p = 0; p < n; p++) { vector<pair<int, int>> nx; for (auto [y, z] : cur) for (int o : opt) nx.push_back({y * 3 + o / 3, z * 3 + o % 3}); cur.swap(nx); }
    for (auto [y, z] : cur) if (!seen[(size_t)y * V3 + z]) { seen[(size_t)y * V3 + z] = 1; out.push_back({y, z}); } }
  sort(out.begin(), out.end()); return out; }

int main(int argc, char** argv) { bool once = argc > 1 && string(argv[1]) == "once";   // once: the list of phases runs once, then nothing happens any more
  string line; int pd = -1, pn = -1;
  while (getline(cin, line)) { if (line.empty()) continue; istringstream in(line); in >> d >> n; if (d != pd || n != pn) memo.clear(); pd = d; pn = n;
    V3 = 1; for (int i = 0; i < n; i++) V3 *= 3; I2 = 1 << n; dig.assign(V3, vector<int>(n)); for (int x = 0; x < V3; x++) { int t = x; for (int p = n - 1; p >= 0; p--) { dig[x][p] = t % 3; t /= 3; } }
    auto rd = [&](vector<R1>& P) { int k; in >> k; while (k--) { R1 r; in >> r.hear >> r.same >> r.need >> r.pred; P.push_back(r); } };
    int k; in >> k; vector<Ph> A(k); for (auto& p : A) { rd(p.stem); in >> p.kind; if (p.kind) for (int i = 0; i < 6; i++) in >> p.f[i]; rd(p.a); rd(p.b); }
    // step[phase][old inputs] = set of (new inputs, set of decided values, set of machines that end with nothing)
    vector<vector<set<array<int, 3>>>> step(k, vector<set<array<int, 3>>>(I2));
    typedef bitset<256> Out;                       // what one phase can decide: bit W*2^n + (set of machines that end with nothing), W = set of values decided
    for (int t = 0; t < k; t++) { auto& p = A[t];
      map<int, vector<int>> ca; auto pa = [&](int x) -> vector<int>& { auto& v = ca[x]; if (v.empty()) v = path(p.a, x); return v; };
      auto decs = [&](int z) { int W = 0, un = 0; for (int q = 0; q < n; q++) { int v = dig[z][q]; if (v == 2) un |= 1 << q; else W |= 1 << v; } return W * I2 + un; };
      vector<Out> dz(V3); vector<char> dk(V3, 0); auto pd = [&](int z) -> Out& { if (!dk[z]) { dk[z] = 1; if (p.b.empty()) dz[z][decs(z)] = 1; else for (int c : path(p.b, z)) dz[z][decs(c)] = 1; } return dz[z]; };   // field z -> possible decisions
      map<int, vector<pair<int, Out>>> split; auto sp = [&](int w) -> vector<pair<int, Out>>& { auto& v = split[w]; if (!v.empty()) return v;   // sent field w -> (field on the way to the inputs, possible decisions with it)
        if (!p.kind) { Out o; if (p.b.empty()) o[I2 - 1] = 1; else o = pd(w); v.push_back({w, o}); return v; }
        vector<Out> byY(V3); for (auto [y, z] : forkOf(p.f, w)) byY[y] |= pd(z); for (int y = 0; y < V3; y++) if (byY[y].any()) v.push_back({y, byY[y]}); return v; };
      for (int inp = 0; inp < I2; inp++) { int x0 = 0; for (int q = 0; q < n; q++) x0 = x0 * 3 + (inp >> q & 1);
        auto news = [&](int y) { int r = 0; for (int q = 0; q < n; q++) { int v = dig[y][q]; if (v == 2) v = inp >> q & 1; r |= v << q; } return r; };
        vector<Out> acc(I2);
        for (int w : path(p.stem, x0)) for (auto& [y, D] : sp(w)) { set<int> I; if (p.a.empty()) I = {p.kind ? news(y) : inp}; else for (int i : pa(y)) I.insert(news(i)); for (int i : I) acc[i] |= D; }
        for (int i = 0; i < I2; i++) for (int o = 0; o < 4 * I2; o++) if (acc[i][o]) step[t][inp].insert({i, o / I2, o % I2}); } }
    // verdicts on real runs: a fixed machine p, full input vectors
    bool differ = false, hang = false;
    { set<array<int, 3>> seen; vector<array<int, 3>> todo; for (int i = 0; i < I2; i++) { todo.push_back({0, i, 0}); seen.insert({0, i, 0}); }
      while (!todo.empty()) { auto [t, i, W] = todo.back(); todo.pop_back(); for (auto& [j, X, un] : step[t][i]) { array<int, 3> s{(t + 1) % k, j, W | X}; if (s[2] == 3) differ = true; if (seen.insert(s).second) todo.push_back(s); } } }
    for (int p = 0; p < n; p++) { vector<vector<char>> al(k, vector<char>(I2, 1)); bool ch = true;
      while (ch) { ch = false; for (int t = 0; t < k; t++) for (int i = 0; i < I2; i++) if (al[t][i]) { bool ok = false; for (auto& [j, X, un] : step[t][i]) if ((un >> p & 1) && al[(t + 1) % k][j]) { ok = true; break; } if (!ok) { al[t][i] = 0; ch = true; } } }
      for (int i = 0; i < I2; i++) if (al[0][i]) hang = true; }
    if (once) { differ = false; hang = false; set<pair<int, int>> cur; for (int i = 0; i < I2; i++) cur.insert({i, 0});
      for (int t = 0; t < k; t++) { set<pair<int, int>> nx; for (auto [i, W] : cur) for (auto& [j, X, un] : step[t][i]) { nx.insert({j, W | X}); if ((W | X) == 3) differ = true; } cur = nx; }
      for (int p = 0; p < n; p++) { set<int> al; for (int i = 0; i < I2; i++) al.insert(i); for (int t = 0; t < k; t++) { set<int> nx; for (int i : al) for (auto& [j, X, un] : step[t][i]) if (un >> p & 1) nx.insert(j); al = nx; } if (!al.empty()) hang = true; } }
    printf("9 %d %d", (int)differ, (int)hang);
    for (int t = 0; t < k; t++) { vector<ull> D(n + 1, 0); vector<vector<unsigned>> U(n + 1, vector<unsigned>(2, 0));
      for (int inp = 0; inp < I2; inp++) { int s = __builtin_popcount(inp); for (auto& [j, W, un] : step[t][inp]) { int s2 = __builtin_popcount(j); for (int X = 0; X < 4; X++) if ((X & ~W) == 0) D[s] |= 1ull << (X * (n + 1) + s2);
          for (int p = 0; p < n; p++) if (un >> p & 1) U[s][inp >> p & 1] |= 1u << ((j >> p & 1) * (n + 1) + s2); } }
      printf(" |"); for (int s = 0; s <= n; s++) printf(" %llx %x %x", D[s], U[s][0], U[s][1]); }
    puts(""); fflush(stdout); }
}
