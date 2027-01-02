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
struct G { int pred, need; };       // share need/d
struct N { int hear; bool same; };  // hear = -1: nothing promised
int d, n;
// outputs as bits: 1 = value 0, 2 = value 1, 4 = nothing
int gives(G g, int f, int t) {
  if (!(g.need * n < d * (f + t))) return 4;
  if (g.pred == MIN) return f ? 1 : 2;
  if (g.pred == MOST) return f < t ? 2 : 1;
  return f == 0 ? 2 : t == 0 ? 1 : 4;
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
// Theorem 12, from the definitions. Shares over d, doubled to keep thr_m/2 whole.
bool safe(const Text& T) {
  if (T.g[0].pred == ALL) return false;                 // Def 11.1: a mult instruction in round 1
  if (T.g[0].pred != MOST) return false;                // Def 11.3: it is smor
  int t1 = T.g[0].need, c = T.g[T.ir].need;             // round ir+1
  return t1 >= 2 * (d - c) && t1 >= d - c;              // Def 11.4
}
bool decider(const Text& T, const N* w) { for (int i = 0; i < T.r; i++) if (!(T.g[i].need <= w[i].hear)) return false; return true; }
bool unifier(const Text& T, const N* w) {
  if (T.g[0].pred == ALL) return false;
  int t = T.g[0].need, h = w[0].hear; int border2 = max(2 * (d - t), 2 * d - t);  // twice the border threshold (Def 9)
  if (!(h >= t && (h >= t || 2 * h >= border2))) return false;
  for (int i = 0; i < T.ir; i++) if (w[i].same) { bool ok = true;
    for (int j = 1; j <= i; j++) ok = false;            // rounds 2..i have no mult instruction here, so they are preserving (Def 6)
    for (int j = i + 1; j < T.ir; j++) if (!(T.g[j].need <= w[j].hear)) ok = false;
    if (ok) return true; }
  return false;
}
int main(int c, char** v) {
  int list = c > 7 ? atoi(v[7]) : 0;  // print every algorithm with the answers for this many machines
  d = atoi(v[1]); int r = atoi(v[2]), M = atoi(v[3]), nmax = c > 4 ? atoi(v[4]) : 2 * d + 1; long cap = c > 5 ? atol(v[5]) : 0; srand(c > 6 ? atoi(v[6]) : 1);
  long wa = 0, wt = 0, okA = 0, okT = 0, late2 = 0; string exw; long algs = 0, good = 0, badA = 0, badB = 0, low = 0, agreeCut = 0, termCut = 0, sem = 0, semT = 0, badC = 0, badD = 0; vector<vector<int>> rows; map<int, long> first; string ex, exAgree, exTerm; map<string,int> lowkind;
  for (int ir = 1; ir < r; ir++) for (int p = 0; p < 3; p++) { long K = 1; for (int i = 0; i < r; i++) K *= d - 1;
    for (long k = 0; k < K; k++) { Text T; T.r = r; T.ir = ir; long q = k; bool ok = true;
      for (int i = 0; i < r; i++) { int x = q % (d - 1) + 1; q /= d - 1; T.g[i] = { i ? ALL : p, i == 0 && p == MOST ? 2 * x : x }; }
      if (T.g[0].need >= d) ok = false;
      for (int i = 1; i < r; i++) if (p != ALL && T.g[0].need > T.g[i].need) ok = false;   // rule R2
      if (!ok) continue;
      int W = 1 << (2 * r); vector<vector<N>> nets(W, vector<N>(r)); for (int x = 0; x < W; x++) for (int i = 0; i < r; i++) nets[x][i] = { (x >> (2 * i) & 1) ? T.g[i].need : -1, bool(x >> (2 * i + 1) & 1) };
      vector<vector<Rel>> rel(nmax + 1); for (n = 2; n <= nmax; n++) { rel[n].resize(W); for (int x = 0; x < W; x++) rel[n][x] = relation(T, nets[x].data()); }
      for (int g = 0; g < W; g++) { bool eq = false; int hearbits = 0; for (int i = 0; i < r; i++) { eq |= nets[g][i].same; if (nets[g][i].hear >= 0) hearbits |= 1 << (2 * i); } if (eq) continue;
        vector<int> above; for (int x = 0; x < W; x++) if ((x & hearbits) == hearbits) above.push_back(x);
        for (int m = 1; m <= M; m++) { long C = 1; for (int i = 0; i < m; i++) C *= above.size(); long todo = cap && C > cap ? cap : C;
          for (long y = 0; y < todo; y++) { long z = todo < C ? (long)(((u64)rand() << 31 ^ rand()) % C) : y; vector<int> sp; for (int i = 0; i < m; i++) { sp.push_back(above[z % above.size()]); z /= above.size(); }
            bool T12 = safe(T); if (T12) { bool t = false; for (int i = 0; i < m; i++) if (unifier(T, nets[sp[i]].data())) for (int j = i; j < m; j++) if (decider(T, nets[sp[j]].data())) t = true; T12 = t; }
            algs++; good += T12; int f1 = 0; vector<char> dis(nmax + 1), han(nmax + 1), di2(nmax + 1);
            int b = T.g[T.ir].need, a = T.g[0].pred == MOST ? T.g[0].need / 2 : T.g[0].need; bool A = T.g[0].pred == MOST ? a + b >= d : T.g[0].pred == ALL ? a + max(a, b) >= d : false;
            bool U = false; for (int i = 0; i < m; i++) if (unifier(T, nets[sp[i]].data())) for (int j = i; j < m; j++) if (decider(T, nets[sp[j]].data())) U = true; okA += A; okT += U;
            for (n = 2; n <= nmax; n++) { vector<const Rel*> s; for (int x : sp) s.push_back(&rel[n][x]); dis[n] = disagrees(s, rel[n][g], true); han[n] = hangs(s, rel[n][g]); bool d2 = disagrees(s, rel[n][g], false); di2[n] = d2; if (d2 != dis[n]) { sem++; if (T12) semT++; } if (n == d + 1 && !T12 && !(d2 || han[n])) badC++; if (T12 && d2) badD++; if (list == n) rows.push_back({n, dis[n], d2, han[n]}); if ((dis[n] || han[n]) && !f1) f1 = n; }
            first[T12 ? -1 : f1]++; bool bad = dis[d + 1] == A || di2[d + 1] == A, bat = han[d + 1] == U; for (n = 2; n <= nmax; n++) { if (A && (dis[n] || di2[n])) bad = true; if (U && han[n]) bat = true; if (di2[n] && !di2[d + 1]) late2++; } wa += bad; wt += bat;
            string name = string("d=") + to_string(d) + " ir=" + to_string(ir) + " guards"; { const char* P[] = {"min", "most", "all"}; for (int i = 0; i < r; i++) name += string(" (") + to_string(T.g[i].need) + "," + P[T.g[i].pred] + ")"; name += " global"; auto show = [&](int x) { string a; for (int i = 0; i < r; i++) a += string(" ") + (nets[x][i].hear >= 0 ? "H" : "-") + (nets[x][i].same ? "S" : "-"); return a; }; name += show(g); for (int x : sp) name += " |" + show(x); }
            for (auto& x : rows) printf("%s n=%d %d %d %d\n", name.c_str(), x[0], x[1], x[2], x[3]); rows.clear(); if (list) continue;
            if (T12 && f1) { badA++; if (ex.empty()) ex = name; }
            if (!T12 && !(dis[d + 1] || han[d + 1])) { badB++; if (ex.empty()) ex = name; }
            if (f1 == d + 1) { low++; if (lowkind.size() < 6) lowkind[name]++; }
            for (n = 2; n <= nmax; n++) { if (dis[n] && !dis[d + 1]) { agreeCut++; if (exAgree.empty()) exAgree = name + " n=" + to_string(n); break; } }
            for (n = 2; n <= nmax; n++) { if (han[n] && !han[d + 1]) { termCut++; if (exTerm.empty()) exTerm = name + " n=" + to_string(n); break; } }
          } } } } }
  printf("d=%d, %d rounds, up to %d special phases, 2..%d machines: %ld algorithms, %ld meet Theorem 12\n", d, r, M, nmax, algs, good);
  printf("  meet it but fail for some n: %ld.  do not meet it but solve consensus with d+1=%d: %ld.  %s\n", badA, d + 1, badB, ex.c_str());
  printf("  agreement fails for some n but not for d+1: %ld %s.  termination fails for some n but not for d+1: %ld %s\n", agreeCut, exAgree.c_str(), termCut, exTerm.c_str());
  printf("  agreement condition holds for %ld, termination condition for %ld. Wrong predictions: %ld and %ld. Disagreement (either reading) that shows for some n but not for d+1: %ld\n", okA, okT, wa, wt, late2); printf("  the two readings of a decision (set once / may change) give different answers in %ld (algorithm, n) pairs\n", sem);
  printf("  smallest failing n of those that do not meet it:"); for (auto& x : first) if (x.first >= 0) printf(" %d:%ld", x.first, x.second); puts("");
  printf("  with decisions that may change: meet Theorem 12 but disagree for some n: %ld.  do not meet it but solve consensus with d+1: %ld.  readings differ for algorithms that meet it: %ld\n", badD, badC, semT);
  for (auto& x : lowkind) printf("  fails first at d+1: %s\n", x.first.c_str());
}
