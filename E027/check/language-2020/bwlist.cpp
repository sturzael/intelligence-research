// Algorithms that lie in BOTH languages: the core language of the CAV 2017 paper and the core language of the CONCUR 2020 paper.
// One phase, repeated. Round 1 sends the input (guard min, most or all). Later rounds: all. In round ir the same value goes to the input and to the next field. The last round decides.
// Network: global* s1 global* s2 ... global^omega. The global predicate never has "same". Each sporadic one implies the global one.
// For every such algorithm and every n it computes by exhaustive search: can two DIFFERENT machines decide differently (a decision is set once), and can one machine wait for ever.
// It compares this with Theorem 12 of the CONCUR 2020 paper (arXiv 2004.09621), written out from Definitions 6, 9, 10, 11.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <string>
#include <cstring>
using namespace std; typedef uint64_t u64;
enum { MIN, MOST, ALL };            // guards
struct G { int u, m, op; };            // "only one value and more than u/d heard: take it"; "two values and more than m/d heard: take the smallest (MIN) or most frequent (MOST)". -1: no such line
struct N { int hear; bool same; };  // hear = -1: nothing promised
int d, n;
int gives(G g, int f, int t) {
  if (!f && !t) return 4;
  if (!f || !t) return g.u >= 0 && g.u * n < d * (f + t) ? (f ? 1 : 2) : 4;
  if (g.m < 0 || !(g.m * n < d * (f + t))) return 4;
  return g.op == MIN ? 1 : f < t ? 2 : 1;
}
int fire(G g, int hear, int f, int t) { // all outputs a machine can get when f zeros, t ones and n-f-t blanks are sent
  int b = n - f - t, r = 0;
  for (int i = 0; i <= f; i++) for (int j = 0; j <= t; j++) for (int k = 0; k <= b; k++) if (hear < 0 || hear * n < d * (i + j + k)) r |= gives(g, i, j);
  return r;
}
int id(int f, int t) { return f * (n + 1) + t; }
struct Text { int r, ir; G g[5]; };
// outcome: for a field with counts (f,t): set of pairs (cp,cq) of decisions two machines can get at the end, as 9 bits (cp*3+cq, 0,1,2=nothing)
int fin(const Text& T, const N* w, int i, int f, int t, vector<vector<int>>& memo) {
  int& m = memo[i][id(f, t)]; if (m >= 0) return m;
  int F = fire(T.g[i], w[i].hear, f, t), res = 0;
  if (i == T.r - 1) { for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) if (F >> a & 1 && F >> b & 1 && (!w[i].same || a == b)) res |= 1 << (a * 3 + b); }
  else if (w[i].same) { for (int a = 0; a < 3; a++) if (F >> a & 1) res |= fin(T, w, i + 1, a == 0 ? n : 0, a == 1 ? n : 0, memo); }
  else for (int x = 0; x <= n; x++) for (int y = 0; x + y <= n; y++) { int b = n - x - y; if ((x && !(F & 1)) || (y && !(F & 2)) || (b && !(F & 4))) continue; res |= fin(T, w, i + 1, x, y, memo); }
  return m = res;
}
// state of the run: zeros among the other n-2 machines, xp, xq
int S() { return 4 * (n - 1); }
struct Rel { vector<u64> to; };  // to[s*9+pair] = set of next states
Rel relation(const Text& T, const N* w) {
  Rel R; R.to.assign(S() * 9, 0);
  vector<vector<int>> memo(T.r, vector<int>((n + 1) * (n + 1), -1));
  for (int s = 0; s < S(); s++) {
    int z = s / 4, xp = s >> 1 & 1, xq = s & 1, o = n - 2 - z, f0 = z + !xp + !xq;
    // reachable counts before round ir
    vector<char> cur((n + 1) * (n + 1), 0), nx; cur[id(f0, n - f0)] = 1;
    for (int i = 0; i < T.ir - 1; i++) { nx.assign(cur.size(), 0);
      for (int f = 0; f <= n; f++) for (int t = 0; f + t <= n; t++) if (cur[id(f, t)]) { int F = fire(T.g[i], w[i].hear, f, t);
        if (w[i].same) { if (F & 1) nx[id(n, 0)] = 1; if (F & 2) nx[id(0, n)] = 1; if (F & 4) nx[id(0, 0)] = 1; }
        else for (int x = 0; x <= n; x++) for (int y = 0; x + y <= n; y++) { int b = n - x - y; if ((x && !(F & 1)) || (y && !(F & 2)) || (b && !(F & 4))) continue; nx[id(x, y)] = 1; } }
      cur = nx; }
    bool did[8] = {0};
    for (int f = 0; f <= n; f++) for (int t = 0; f + t <= n; t++) if (cur[id(f, t)]) {
      int i = T.ir - 1, F = fire(T.g[i], w[i].hear, f, t);
      for (int part = 0; part < 3; part++) {
        int Q = w[i].same ? F & (1 << part) : (part == 0 ? F : 0); if (!Q || did[Q]) continue; did[Q] = true;
        for (int yp = 0; yp < 3; yp++) if (Q >> yp & 1) for (int yq = 0; yq < 3; yq++) if (Q >> yq & 1)
          for (int a0 = 0; a0 <= z; a0++) { if (a0 && !(Q & 1)) break; for (int a1 = 0; a0 + a1 <= z; a1++) { if (a1 && !(Q & 2)) break; int ab = z - a0 - a1; if (ab && !(Q & 4)) continue;
          for (int b0 = 0; b0 <= o; b0++) { if (b0 && !(Q & 1)) break; for (int b1 = 0; b0 + b1 <= o; b1++) { if (b1 && !(Q & 2)) break; int bb = o - b0 - b1; if (bb && !(Q & 4)) continue;
            int yf = a0 + b0 + (yp == 0) + (yq == 0), yt = a1 + b1 + (yp == 1) + (yq == 1);
            int z2 = a0 + ab + b0, xp2 = yp == 2 ? xp : yp, xq2 = yq == 2 ? xq : yq, s2 = z2 * 4 + xp2 * 2 + xq2;
            int D = fin(T, w, T.ir, yf, yt, memo);
            for (int c = 0; c < 9; c++) if (D >> c & 1) R.to[s * 9 + c] |= 1ull << s2;
          } } } }
      }
    }
  }
  return R;
}
// does some machine wait for ever? does a disagreement exist?
bool hangs(const vector<const Rel*>& spor, const Rel& glob) {
  int m = S(); u64 all = m == 64 ? ~0ull : (1ull << m) - 1;
  auto stay = [&](const Rel& R, int s) { return R.to[s * 9 + 6] | R.to[s * 9 + 7] | R.to[s * 9 + 8]; };
  u64 good = all; while (1) { u64 k = 0; for (int s = 0; s < m; s++) if (good >> s & 1 && stay(glob, s) & good) k |= 1ull << s; if (k == good) break; good = k; }
  for (int j = (int)spor.size() - 1; j >= 0; j--) { u64 g = 0; for (int s = 0; s < m; s++) if (stay(*spor[j], s) & good) g |= 1ull << s;
    while (1) { u64 k = g; for (int s = 0; s < m; s++) if (stay(glob, s) & g) k |= 1ull << s; if (k == g) break; g = k; } good = g; }
  return good != 0;
}
bool disagrees(const vector<const Rel*>& spor, const Rel& glob, bool once) { // p decides 0 and q decides 1. once: a decision is never overwritten, so the FIRST decisions count
  int m = S(), J = spor.size(); vector<u64> at((J + 1) * 4, 0); at[0] = m == 64 ? ~0ull : (1ull << m) - 1; bool ch = true;
  while (ch) { ch = false;
    for (int j = 0; j <= J; j++) for (int st = 0; st < 4; st++) for (int s = 0; s < m; s++) if (at[j * 4 + st] >> s & 1)
      for (int c = 0; c < 9; c++) { int cp = c / 3, cq = c % 3, st2 = st;
        if (!(st & 1)) { if (cp == 0) st2 |= 1; else if (once && cp == 1) continue; }
        if (!(st & 2)) { if (cq == 1) st2 |= 2; else if (once && cq == 0) continue; }
        for (int g = 0; g < 2; g++) { if (g && j == J) continue; const Rel& R = g ? *spor[j] : glob; u64 x = R.to[s * 9 + c]; if (!x) continue; if (st2 == 3) return true; u64& y = at[(j + g) * 4 + st2]; if (x & ~y) { y |= x; ch = true; } } } }
  return false;
}
// Theorem 12 of arXiv 2004.09621 for its whole core language with at most one "two values" line per round. Shares over d, doubled where halves occur.
bool preserving(G g, int h) { return g.u < 0 || g.m < 0 || h < max(g.u, g.m); }
bool solosafe(G g, int h) { return g.u >= 0 && g.u <= h; }
bool safe(const Text& T) {
  for (int i = 0; i < T.r; i++) if (T.g[i].u < 0) return false;
  if (T.g[0].m < 0 || T.g[0].op != MOST) return false;
  int c = T.g[T.ir].u; return T.g[0].m >= 2 * (d - c) && T.g[0].u >= d - c;
}
bool decider(const Text& T, const N* w) { for (int i = 0; i < T.r; i++) if (!solosafe(T.g[i], w[i].hear)) return false; return true; }
bool unifier(const Text& T, const N* w) {
  int h = w[0].hear, border2 = max(2 * (d - T.g[0].u), 2 * d - T.g[0].m);
  if (!(h >= T.g[0].m && (h >= T.g[0].u || 2 * h >= border2))) return false;
  for (int i = 0; i < T.ir; i++) if (w[i].same) { bool ok = true;
    for (int j = 1; j <= i; j++) if (preserving(T.g[j], w[j].hear)) ok = false;
    for (int j = i + 1; j < T.ir; j++) if (!solosafe(T.g[j], w[j].hear)) ok = false;
    if (ok) return true; }
  return false;
}
bool assumption(const Text& T, const N* g) {  // Assumption 1 and Proviso 1
  if (T.g[T.ir].m >= 0) return false;
  for (int i = 0; i < T.r; i++) { if (g[i].same) return false; if (T.g[i].u >= 0 && T.g[i].u < g[i].hear) return false; if (T.g[i].m >= 0 && T.g[i].m < g[i].hear) return false; if (preserving(T.g[i], g[i].hear)) break; }
  return true;
}
string text(const Text& T, const vector<vector<N>>& w) {
  string s = "ir=" + to_string(T.ir); for (int i = 0; i < T.r; i++) { G g = T.g[i]; s += " (one:" + (g.u < 0 ? string("-") : to_string(g.u)) + " two:" + (g.m < 0 ? string("-") : to_string(g.m) + (g.op == MIN ? "min" : "most")) + ")"; }
  for (size_t j = 0; j < w.size(); j++) { s += j ? " |" : " global"; for (N x : w[j]) s += " " + (x.hear < 0 ? string("-") : to_string(x.hear)) + (x.same ? "S" : ""); } return s;
}
int main(int c, char** v) {  // d, rounds, most special phases, samples, seed, nmax
  d = atoi(v[1]); int r = atoi(v[2]), M = atoi(v[3]); long want = atol(v[4]); srand(atoi(v[5])); int nmax = c > 6 ? atoi(v[6]) : 2 * d + 1;
  long got = 0, good = 0, wrong1 = 0, wrong2 = 0, late = 0, lateA = 0, lateH = 0, atD = 0; map<int, long> first; vector<string> ex1, ex2, exA, exH;
  while (got < want) { Text T; T.r = r; T.ir = 1 + rand() % (r - 1); int bias = rand() % 3;
    for (int i = 0; i < r; i++) { G& g = T.g[i]; g.u = rand() % (d + 1) - 1; g.op = rand() % 2 ? MOST : MIN; g.m = rand() % (d + 1) - 1; if (g.m > 0 && g.op == MOST) { g.m = 2 * (g.m / 2); }
      if (i == T.ir) g.m = -1; if (bias && g.u < 0) g.u = d - 1; if (bias == 2 && i == 0) { g.op = MOST; g.m = 2 * ((d - 1) / 2) - 2 * (rand() % 2); if (g.m < 0) g.m = 0; g.u = d - 1 - rand() % 2; } }
    vector<vector<N>> w(1 + 1 + rand() % M, vector<N>(r)); for (int i = 0; i < r; i++) w[0][i] = { rand() % 2 ? -1 : rand() % d, false };
    for (size_t j = 1; j < w.size(); j++) for (int i = 0; i < r; i++) { int top = max(T.g[i].u, T.g[i].m); int h = rand() % 3 ? max(top, w[0][i].hear) : w[0][i].hear + rand() % (d - w[0][i].hear); w[j][i] = { h, rand() % 2 == 0 }; }
    if (!assumption(T, w[0].data())) continue; got++;
    bool T12 = safe(T); if (T12) { bool t = false; for (size_t i = 1; i < w.size(); i++) if (unifier(T, w[i].data())) for (size_t j = i; j < w.size(); j++) if (decider(T, w[j].data())) t = true; T12 = t; } good += T12;
    vector<char> dis(nmax + 1), han(nmax + 1); int f1 = 0, fa = 0, fh = 0;
    for (n = 2; n <= nmax; n++) { vector<Rel> R; for (auto& x : w) R.push_back(relation(T, x.data())); vector<const Rel*> s; for (size_t j = 1; j < R.size(); j++) s.push_back(&R[j]); dis[n] = disagrees(s, R[0], true); han[n] = hangs(s, R[0]);
      printf("LIST n=%d %d %d  %s\n", n, (int)dis[n], (int)han[n], text(T, w).c_str()); if (!f1 && (dis[n] || han[n])) f1 = n; if (!fa && dis[n]) fa = n; if (!fh && han[n]) fh = n; }
    if (T12 && f1) { wrong1++; if (ex1.size() < 3) ex1.push_back(text(T, w) + " fails n=" + to_string(f1)); }
    bool okd = !dis[d + 1] && !han[d + 1]; if (!T12) first[f1]++;
    if (!T12 && okd) { wrong2++; if (ex2.size() < 5) ex2.push_back(text(T, w) + " first failure n=" + to_string(f1)); }
    if (fa && !dis[d + 1]) { lateA++; if (exA.size() < 5) exA.push_back(text(T, w) + " disagreement at n=" + to_string(fa)); }
    if (fh && !han[d + 1]) { lateH++; if (exH.size() < 5) exH.push_back(text(T, w) + " waits for ever at n=" + to_string(fh)); }
  }
  printf("d=%d, %d rounds, up to %d special phases, 2..%d machines, %ld random algorithms, %ld meet Theorem 12\n", d, r, M, nmax, got, good);
  printf("  meet it but fail for some n: %ld\n", wrong1); for (auto& x : ex1) printf("    %s\n", x.c_str());
  printf("  do not meet it but solve consensus with d+1=%d machines: %ld\n", d + 1, wrong2); for (auto& x : ex2) printf("    %s\n", x.c_str());
  printf("  disagreement for some n but not for d+1: %ld\n", lateA); for (auto& x : exA) printf("    %s\n", x.c_str());
  printf("  waiting for ever for some n but not for d+1: %ld\n", lateH); for (auto& x : exH) printf("    %s\n", x.c_str());
  printf("  smallest failing n of those that do not meet it (0 = none up to the limit):"); for (auto& x : first) printf(" %d:%ld", x.first, x.second); puts("");
}
