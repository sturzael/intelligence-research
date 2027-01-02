// Plays through everything that n machines can do, for algorithms with leaders and timestamps. Written from the definitions in Model.lean and Leaders.lean only.
// An algorithm here is a finite list of phases, followed for ever by phases that do nothing. So "hangs" means: some machine has decided nothing in any phase of the list.
//   slow run SEED COUNT D STAMPED NMAX [MIX]   random legal algorithms; looks for a violation of the cutoff theorem
//   slow read D STAMPED NMAX                   algorithms from standard input, one per line; prints for every n: disagrees, hangs
//   slow list SEED COUNT D STAMPED [MIX]       prints random legal algorithms
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
enum Pred { ANY, MIN, MOST, ALL };
enum Way { EVERY, CAST, CONV };
struct Guard { int k; int pred; int need() const { return pred == MOST ? 2 * k : k; } };
struct Link { int way, hear, same, lead; };                       // hear = -1: no promise
struct Line { Link k; Guard G; shared_ptr<Line> rest; };          // rest = null: last
typedef shared_ptr<Line> OLine;
struct Stage { char kind; Link k; Guard G, H; shared_ptr<Stage> rest; OLine a, b; }; // 's', 'f', 'p' (apart)
typedef shared_ptr<Stage> PStage;
typedef vector<PStage> Algo;

// ---------- the rules ----------
bool guardFits(int d, bool onInputs, const Link& k, const Guard& G) {
  if (!(G.need() < d)) return false;
  if (G.need() == 0 && G.pred != ANY) return false;
  if ((G.pred == MIN || G.pred == MOST) && !onInputs) return false;
  if (k.hear >= 0 && !(k.hear < d && (G.need() == 0 || G.need() == k.hear))) return false;
  return true;
}
bool linkFits(int d, bool st, bool onInputs, const Link& k, const Guard& G) {
  if (!guardFits(d, onInputs, k, G)) return false;
  if (k.way == CAST && !(G.need() == 0 && k.hear < 0)) return false;
  if (k.lead && k.way != CAST) return false;
  if (st && onInputs && G.pred != ANY) return false;
  return true;
}
bool lineFits(int d, bool st, bool b, const OLine& P) {
  if (!linkFits(d, st, b, P->k, P->G)) return false;
  if (!P->rest) return P->k.way != CONV;
  return lineFits(d, st, false, P->rest);
}
bool stageFits(int d, bool st, bool b, const PStage& A) {
  if (A->kind == 's') return linkFits(d, st, b, A->k, A->G) && stageFits(d, st, false, A->rest);
  if (A->kind == 'p') return (!A->a || lineFits(d, st, b, A->a)) && (!A->b || lineFits(d, st, b, A->b));
  if (!linkFits(d, st, b, A->k, A->G) || !linkFits(d, st, b, A->k, A->H)) return false;
  if (A->a && !lineFits(d, st, false, A->a)) return false;
  if (A->b && !lineFits(d, st, false, A->b)) return false;
  if (!A->a || !A->b) {
    if (A->k.way == CONV) return false;
    if (A->a && A->a->k.way == CAST) return false;
    if (A->b && A->b->k.way == CAST) return false;
  }
  return true;
}
void lineGuards(const OLine& P, vector<Guard>& v) { for (OLine p = P; p; p = p->rest) v.push_back(p->G); }
void stageGuards(const PStage& A, vector<Guard>& v) {
  if (A->kind == 's') { v.push_back(A->G); stageGuards(A->rest, v); return; }
  if (A->kind == 'f') { v.push_back(A->G); v.push_back(A->H); }
  lineGuards(A->a, v); lineGuards(A->b, v);
}
bool guardLe(const Guard& G, const Guard& H) { return G.need() <= H.need() && (G.pred == ANY || G.pred == H.pred || H.pred == ALL); }
bool legal(int d, bool st, const Algo& A) {
  vector<Guard> v;
  for (auto& s : A) { if (!stageFits(d, st, true, s)) return false; stageGuards(s, v); }
  for (auto& g : v) for (auto& h : v) if (!guardLe(g, h) && !guardLe(h, g)) return false;
  return true;
}
bool lineLight(bool after, const OLine& P) {
  if (after && P->G.need() != 0) return false;
  return !P->rest || lineLight(P->k.way == CONV, P->rest);
}
bool stageLight(bool after, const PStage& A) {
  if (A->kind == 's') return (!after || A->G.need() == 0) && stageLight(A->k.way == CONV, A->rest);
  if (A->kind == 'f') return (!after || (A->G.need() == 0 && A->H.need() == 0)) && (!A->a || lineLight(A->k.way == CONV, A->a)) && (!A->b || lineLight(A->k.way == CONV, A->b));
  return (!A->a || lineLight(after, A->a)) && (!A->b || lineLight(after, A->b));
}

// ---------- the system with n machines ----------
// A field is a number in base 3, digit p: 0 = blank, 1 = false, 2 = true. A group is a bit mask.
struct Sys {
  int d, n; bool st; int F; vector<vector<int>> dig; vector<int> p3;
  Sys(int d, int n, bool st) : d(d), n(n), st(st) {
    p3.assign(n + 1, 1); for (int i = 0; i < n; i++) p3[i + 1] = 3 * p3[i];
    F = p3[n]; dig.assign(F, vector<int>(n)); for (int f = 0; f < F; f++) for (int p = 0, g = f; p < n; p++, g /= 3) dig[f][p] = g % 3;
  }
  typedef vector<array<int, 2>> Sent;                             // Sent[S][v]
  Sent sendField(int f) const { Sent X(1 << n); for (int S = 0; S < 1 << n; S++) { X[S] = {0, 0}; for (int q = 0; q < n; q++) if (S >> q & 1 && dig[f][q]) X[S][dig[f][q] - 1]++; } return X; }
  Sent sendInputs(const vector<int>& a, const vector<int>& time) const {
    Sent X(1 << n);
    for (int S = 0; S < 1 << n; S++) {
      X[S] = {0, 0};
      if (!st) { for (int q = 0; q < n; q++) if (S >> q & 1) X[S][a[q]]++; continue; }
      int best = -1, val = 0;
      for (int q = 0; q < n; q++) if (S >> q & 1) { if (time[q] > best) best = time[q], val = a[q]; else if (time[q] == best && a[q] == 0) val = 0; }
      if (best >= 0) X[S][val] = __builtin_popcount(S);
    }
    return X;
  }
  bool allows(const Guard& G, const array<int, 2>& h, int v) const {
    if (!(G.need() * n < d * (h[0] + h[1]))) return false;
    switch (G.pred) {
      case ANY: return h[v] > 0;
      case ALL: return h[1 - v] == 0;
      case MIN: return v ? h[0] == 0 : h[0] > 0;
      default: return v ? h[0] < h[1] : h[1] <= h[0];
    }
  }
  int gives(const Guard& G, const array<int, 2>& h) const { int m = (allows(G, h, 0) ? 2 : 0) | (allows(G, h, 1) ? 4 : 0); return m ? m : 1; } // set of digits
  // May machine p hear S (everything but `same`)?
  bool may(const Link& k, int l, int p, int S) const {
    if (k.hear >= 0 && (k.way != CONV || p == l) && !(k.hear * n < d * __builtin_popcount(S))) return false;
    return !k.lead || (S >> l & 1);
  }
  // All pairs (y, z) that a round can write; calls out(y, z).
  template <class T> void round2(const Link& k, int l, const Guard& G, const Guard& H, const Sent& X, T out) const {
    auto pairs = [&](int p, int S) -> int {                       // set of pairs 3*z+y for machine p if it hears S
      if (k.way == CONV && p != l) return 1;
      int C = k.way == CAST ? S & (1 << l) : S, m = 0, gy = gives(G, X[C]), gz = gives(H, X[C]);
      for (int z = 0; z < 3; z++) for (int y = 0; y < 3; y++) if (gy >> y & 1 && gz >> z & 1) m |= 1 << (3 * z + y);
      return m;
    };
    vector<vector<int>> todo;                                     // per machine, the pairs it can write
    if (k.same) { set<vector<int>> seen; for (int S = 0; S < 1 << n; S++) { bool ok = true; for (int p = 0; p < n; p++) ok = ok && may(k, l, p, S); if (!ok) continue; vector<int> w; for (int p = 0; p < n; p++) w.push_back(pairs(p, S)); if (seen.insert(w).second) todo.push_back(w); } }
    else { vector<int> w; for (int p = 0; p < n; p++) { int m = 0; for (int S = 0; S < 1 << n; S++) if (may(k, l, p, S)) m |= pairs(p, S); w.push_back(m); } todo.push_back(w); }
    for (auto& w : todo) {
      function<void(int, int, int)> go = [&](int p, int y, int z) { if (p == n) { out(y, z); return; } for (int c = 0; c < 9; c++) if (w[p] >> c & 1) go(p + 1, y + p3[p] * (c % 3), z + p3[p] * (c / 3)); };
      go(0, 0, 0);
    }
  }
  vector<char> round1(const Link& k, int l, const Guard& G, const Sent& X) const { // all fields that a round can write
    vector<char> r(F, 0);
    if (!k.same) { // the two copies of the field need not agree in round2, so one field is done on its own
      vector<int> w; for (int p = 0; p < n; p++) { int m = 0; if (k.way == CONV && p != l) m = 1; else for (int S = 0; S < 1 << n; S++) if (may(k, l, p, S)) m |= gives(G, X[k.way == CAST ? S & (1 << l) : S]); w.push_back(m); }
      for (int f = 0; f < F; f++) { bool ok = true; for (int p = 0; p < n; p++) ok = ok && (w[p] >> dig[f][p] & 1); r[f] = ok; }
    } else for (int S = 0; S < 1 << n; S++) {
      bool ok = true; for (int p = 0; p < n; p++) ok = ok && may(k, l, p, S); if (!ok) continue;
      int g = gives(G, X[k.way == CAST ? S & (1 << l) : S]);
      for (int f = 0; f < F; f++) { bool ok = true; for (int p = 0; p < n; p++) ok = ok && ((k.way == CONV && p != l ? 1 : g) >> dig[f][p] & 1); if (ok) r[f] = 1; }
    }
    return r;
  }
  mutable map<tuple<const void*, int, int>, vector<char>> memoL;
  vector<char> lineRun(const OLine& P, int l, const Sent& X) const {
    auto r = round1(P->k, l, P->G, X); if (!P->rest) return r;
    vector<char> out(F, 0); for (int f = 0; f < F; f++) if (r[f]) { auto& s = lineField(P->rest, l, f); for (int g = 0; g < F; g++) out[g] |= s[g]; }
    return out;
  }
  const vector<char>& lineField(const OLine& P, int l, int f) const { auto key = make_tuple((const void*)P.get(), l, f); auto it = memoL.find(key); if (it != memoL.end()) return it->second; return memoL[key] = lineRun(P, l, sendField(f)); }
  // What matters of a decision field: does somebody decide false, does somebody decide true, and is machine 0 blank. 8 summaries, as a set of 8 bits.
  int summary(int c) const { int s = 0; for (int p = 0; p < n; p++) { if (dig[c][p] == 1) s |= 1; if (dig[c][p] == 2) s |= 2; } if (dig[c][0] == 0) s |= 4; return s; }
  int summaries(const vector<char>& cs) const { int m = 0; for (int c = 0; c < F; c++) if (cs[c]) m |= 1 << summary(c); return m; }
  // For every field i of new inputs: the set of summaries of decisions that can go with it.
  typedef vector<unsigned char> Out;
  mutable map<tuple<const void*, int, int>, Out> memoS;
  Out stageRun(const PStage& A, int l, const Sent& X) const {
    Out out(F, 0);
    if (A->kind == 's') {
      auto r = round1(A->k, l, A->G, X);
      for (int y = 0; y < F; y++) if (r[y]) { auto key = make_tuple((const void*)A->rest.get(), l, y); if (!memoS.count(key)) { auto o = stageRun(A->rest, l, sendField(y)); memoS[key] = o; } auto& o = memoS[key]; for (int i = 0; i < F; i++) out[i] |= o[i]; }
    } else if (A->kind == 'p') {
      vector<char> blank(F, 0); blank[0] = 1;
      auto is = A->a ? lineRun(A->a, l, X) : blank, cs = A->b ? lineRun(A->b, l, X) : blank; int m = summaries(cs);
      for (int i = 0; i < F; i++) if (is[i]) out[i] |= m;
    } else {
      vector<int> withY(F, 0), ofZ(F, 0);
      for (int z = 0; z < F; z++) ofZ[z] = -1;
      round2(A->k, l, A->G, A->H, X, [&](int y, int z) { if (ofZ[z] < 0) ofZ[z] = A->b ? summaries(lineField(A->b, l, z)) : 1 << summary(z); withY[y] |= ofZ[z]; });
      for (int y = 0; y < F; y++) if (withY[y]) { if (!A->a) out[y] |= withY[y]; else { auto& is = lineField(A->a, l, y); for (int i = 0; i < F; i++) if (is[i]) out[i] |= withY[y]; } }
    }
    return out;
  }
  // (some run disagrees, some run leaves machine 0 undecided, some run decides at all). Machines are interchangeable in the definitions, so machine 0 stands for any.
  array<bool, 3> check(const Algo& A) const {
    memoL.clear(); memoS.clear();
    // a state: inputs, times, flags: 1 = false was decided, 2 = true was decided, 4 = machine 0 is undecided
    typedef pair<vector<int>, vector<int>> In; map<In, int> states; // set of flag values, as 8 bits
    for (int a = 0; a < 1 << n; a++) { In s; for (int p = 0; p < n; p++) s.first.push_back(a >> p & 1); s.second.assign(n, 0); states[s] = 1 << 4; }
    for (size_t t = 0; t < A.size(); t++) {
      map<In, int> nx; map<Sent, vector<Out>> memo;
      for (auto& [s, flags] : states) {
        Sent X = sendInputs(s.first, s.second); auto it = memo.find(X);
        if (it == memo.end()) { vector<Out> o; for (int l = 0; l < n; l++) o.push_back(stageRun(A[t], l, X)); it = memo.emplace(X, o).first; }
        for (int l = 0; l < n; l++) for (int i = 0; i < F; i++) if (int m = it->second[l][i]) {
          In s2 = s; for (int p = 0; p < n; p++) if (dig[i][p]) { s2.first[p] = dig[i][p] - 1; s2.second[p] = st ? (int)t + 1 : 0; } // without timestamps nobody ever looks at the times
          int nf = 0; for (int f = 0; f < 8; f++) if (flags >> f & 1) for (int c = 0; c < 8; c++) if (m >> c & 1) nf |= 1 << (((f | c) & 3) | (f & c & 4));
          nx[s2] |= nf;
        }
      }
      states.swap(nx);
    }
    array<bool, 3> r = {false, false, false};
    for (auto& [s, fl] : states) for (int f = 0; f < 8; f++) if (fl >> f & 1) { if ((f & 3) == 3) r[0] = true; if (f & 4) r[1] = true; if (f & 3) r[2] = true; }
    return r;
  }
};

// ---------- text ----------
string txt(const Link& k) { return to_string(k.way) + " " + to_string(k.hear) + " " + to_string(k.same) + " " + to_string(k.lead) + " "; }
string txt(const Guard& G) { return to_string(G.k) + " " + to_string(G.pred) + " "; }
string txt(const OLine& P) { if (!P) return "- "; return string(P->rest ? "M " : "L ") + txt(P->k) + txt(P->G) + (P->rest ? txt(P->rest) : ""); }
string txt(const PStage& A) { if (A->kind == 's') return "S " + txt(A->k) + txt(A->G) + txt(A->rest); if (A->kind == 'f') return "F " + txt(A->k) + txt(A->G) + txt(A->H) + txt(A->a) + txt(A->b); return "A " + txt(A->a) + txt(A->b); }
string txt(const Algo& A) { string s; for (auto& p : A) s += txt(p) + "; "; return s; }
Link rl(istream& i) { Link k; i >> k.way >> k.hear >> k.same >> k.lead; return k; }
Guard rg(istream& i) { Guard g; i >> g.k >> g.pred; return g; }
OLine rline(istream& i) { string w; i >> w; if (w == "-") return nullptr; auto P = make_shared<Line>(); P->k = rl(i); P->G = rg(i); if (w == "M") P->rest = rline(i); return P; }
PStage rstage(istream& i) { string w; i >> w; if (!i) return nullptr; auto A = make_shared<Stage>(); if (w == "A") { A->kind = 'p'; A->a = rline(i); A->b = rline(i); return A; } A->k = rl(i); A->G = rg(i); if (w == "S") { A->kind = 's'; A->rest = rstage(i); } else { A->kind = 'f'; A->H = rg(i); A->a = rline(i); A->b = rline(i); } return A; }
Algo parse(const string& s) { stringstream i(s); Algo A; while (auto p = rstage(i)) { A.push_back(p); string semi; i >> semi; } return A; }

// ---------- random legal algorithms ----------
mt19937_64 rng; int R(int k) { return rng() % k; } bool P(int percent) { return R(100) < percent; }
struct Gen {
  int d; bool st; vector<Guard> pool; int promise;
  Gen(int d, bool st) : d(d), st(st) {
    promise = 20 + R(75);
    vector<Guard> all; for (int pr = 0; pr < 4; pr++) for (int k = 0; k < d; k++) { Guard g{k, pr}; if (g.need() < d && (g.need() > 0 || pr == ANY) && !(st && (pr == MIN || pr == MOST))) all.push_back(g); }
    shuffle(all.begin(), all.end(), rng); pool.push_back({0, ANY});
    for (auto& g : all) { bool ok = true; for (auto& h : pool) ok = ok && (guardLe(g, h) || guardLe(h, g)); if (ok && P(80)) pool.push_back(g); }
  }
  // a link and one or two guards that fit it
  void pick(bool onInputs, int way, Link& k, Guard& G, Guard* H) {
    while (true) {
      k.way = way; k.hear = way != CAST && d > 1 && P(promise) ? 1 + R(d - 1) : way != CAST && P(5) ? 0 : -1; k.same = P(promise / 3); k.lead = way == CAST && P(promise);
      G = pool[R(pool.size())]; if (H) *H = pool[R(pool.size())];
      if (linkFits(d, st, onInputs, k, G) && (!H || linkFits(d, st, onInputs, k, *H))) return;
    }
  }
  int way(bool last) { int r = R(10); return r < 5 ? EVERY : r < 8 ? CAST : last ? EVERY : CONV; }
  OLine line(bool onInputs, int depth, bool noCast) {
    auto L = make_shared<Line>(); bool more = depth > 0 && P(40); int w = way(!more); if (noCast && w == CAST) w = EVERY;
    pick(onInputs, w, L->k, L->G, nullptr); if (more) L->rest = line(false, depth - 1, false); return L;
  }
  PStage stage(bool onInputs, int depth) {
    auto A = make_shared<Stage>(); int r = R(10);
    if (depth > 0 && r < 4) { A->kind = 's'; pick(onInputs, way(false), A->k, A->G, nullptr); A->rest = stage(false, depth - 1); }
    else if (r < 8) { A->kind = 'f'; bool ha = P(50), hb = P(60); pick(onInputs, way(!(ha && hb)), A->k, A->G, &A->H); if (ha) A->a = line(false, 1, !hb); if (hb) A->b = line(false, 1, !ha); }
    else { A->kind = 'p'; if (P(75)) A->a = line(onInputs, 2, false); if (P(75)) A->b = line(onInputs, 2, false); }
    return A;
  }
};
// Known shapes with random parts: a leader's ballot, a round that makes all equal, a round that decides, a voting phase. Most random lists never agree, these often do.
PStage shape(int d, bool st, const vector<Guard>& pool) {
  auto pickG = [&](function<bool(Guard)> f) { vector<Guard> c; for (auto& g : pool) if (f(g)) c.push_back(g); return c.empty() ? Guard{0, ANY} : c[R(c.size())]; };
  auto inp = [&](Guard g) { return st ? g.pred == ANY : true; }; auto mid = [&](Guard g) { return g.pred == ANY || g.pred == ALL; };
  auto A = make_shared<Stage>(); bool good = P(60); auto hear = [&](Guard g) { return good && g.need() > 0 ? g.need() : good && P(50) ? d - 1 : -1; };
  auto last = [&](bool onI) { auto L = make_shared<Line>(); if (P(25)) { L->k = {CAST, -1, 0, good}; L->G = {0, ANY}; } else { L->G = pickG([&](Guard g) { return onI ? inp(g) : mid(g); }); L->k = {EVERY, hear(L->G), P(20), 0}; } return L; };
  int r = R(5);
  if (r <= 1) { // ballot
    A->kind = 's'; A->G = pickG([&](Guard g) { return inp(g) && g.need() > 0; }); A->k = {CONV, hear(A->G), 0, 0}; auto B = make_shared<Stage>(); A->rest = B; B->kind = 'f'; B->k = {CAST, -1, 0, good}; B->G = B->H = {0, ANY};
    auto L = last(false); if (L->k.way == CAST) { auto M = make_shared<Line>(); M->G = pickG(mid); M->k = {CONV, hear(M->G), 0, 0}; M->rest = L; L = M; } B->b = L;
  } else if (r == 2) { A->kind = 'p'; A->a = last(true); A->a->k.same = P(70); }
  else if (r == 3) { A->kind = 'p'; A->b = last(true); }
  else if (P(50)) { A->kind = 'f'; A->G = pickG(inp); A->H = pickG([&](Guard g) { return inp(g) && (A->G.need() == 0 || g.need() == 0 || g.need() == A->G.need()); }); int c = max(A->G.need(), A->H.need()); A->k = {EVERY, good && c ? c : -1, P(40), 0}; if (P(40)) A->b = last(false); if (A->b && A->b->k.way == CAST) A->b->k = {EVERY, -1, 0, 0}; }
  else { A->kind = 's'; A->G = pickG(inp); A->k = {EVERY, hear(A->G), P(30), 0}; auto B = make_shared<Stage>(); A->rest = B; B->kind = 'f'; B->G = pickG(mid); B->H = pickG(mid); int c = B->G.need() && B->H.need() && B->G.need() != B->H.need() ? -1 : max(B->G.need(), B->H.need()); B->k = {EVERY, good && c > 0 ? c : -1, P(30), 0}; }
  return A;
}
Algo randomAlgo(int d, bool st, int mix) {
  while (true) { Gen g(d, st); Algo A; int m = 1 + R(3); for (int i = 0; i < m; i++) A.push_back(P(mix) ? shape(d, st, g.pool) : g.stage(true, 2)); if (legal(d, st, A)) return A; }
}

int main(int c, char** v) {
  string mode = c > 1 ? v[1] : "";
  if (mode == "list") { rng.seed(atoll(v[2])); for (int i = 0; i < atoi(v[3]); i++) puts(txt(randomAlgo(atoi(v[4]), atoi(v[5]), c > 6 ? atoi(v[6]) : 50)).c_str()); return 0; }
  if (mode == "read") {
    int d = atoi(v[2]); bool st = atoi(v[3]); int N = atoi(v[4]); string s;
    while (getline(cin, s)) { if (s.empty() || s[0] == '#') { puts(s.c_str()); continue; } Algo A = parse(s); bool li = true; for (auto& p : A) li = li && stageLight(false, p); printf("legal %d light %d |", legal(d, st, A), li); for (int n = 1; n <= N; n++) { auto r = Sys(d, n, st).check(A); printf(" %d:%d%d", n, r[0], r[1]); } puts(""); }
    return 0;
  }
  if (mode != "run") { puts("see the top of the file"); return 1; }
  rng.seed(atoll(v[2])); int count = atoi(v[3]), d = atoi(v[4]); bool st = atoi(v[5]); int N = atoi(v[6]), mix = c > 7 ? atoi(v[7]) : 50;
  vector<Sys> sys; for (int n = 1; n <= max(N, d + 1); n++) sys.emplace_back(d, n, st);
  long bad = 0, solved = 0, agree = 0, decidesTotal = 0, lightCount = 0, oneFewer = 0, oneFewerDis = 0, oneFewerHang = 0, smallFail = 0, disN = 0, hangN = 0, hangOnlyDis = 0;
  for (int i = 0; i < count; i++) {
    Algo A = randomAlgo(d, st, mix); bool li = true; for (auto& p : A) li = li && stageLight(false, p); lightCount += li;
    vector<array<bool, 3>> r; for (auto& s : sys) r.push_back(s.check(A));
    auto N1 = r[d]; bool ok1 = !N1[0] && !N1[1]; solved += ok1; agree += !N1[0] && N1[2]; decidesTotal += !N1[1]; disN += N1[0]; hangN += N1[1];
    for (int n = 1; n <= N; n++) {
      auto x = r[n - 1]; bool side = li || n >= d || n == 1;
      bool v1 = x[0] && !N1[0], v2 = x[1] && !(N1[1] || N1[0]);
      if (side && (v1 || v2)) { bad++; printf("VIOLATION n=%d: %d%d, with d+1: %d%d   %s\n", n, x[0], x[1], N1[0], N1[1], txt(A).c_str()); }
      if (side && x[1] && !N1[1]) hangOnlyDis++;
      if (!side && (v1 || v2)) smallFail++;
    }
    auto D = r[d - 1]; if (!D[0] && !D[1] && !ok1) oneFewer++; if (!D[0] && N1[0]) oneFewerDis++; if (!D[1] && N1[1]) oneFewerHang++;
  }
  printf("d=%d stamped=%d n=1..%d mix=%d seed=%s: %d algorithms (%ld light). With d+1 machines: %ld solve, %ld decide and never disagree, %ld always decide, %ld can disagree, %ld can hang. VIOLATIONS %ld.\n", d, st, N, mix, v[2], count, lightCount, solved, agree, decidesTotal, disN, hangN, bad);
  printf("   controls: right with d machines but wrong with d+1: %ld (first disagreement at d+1: %ld, first hang at d+1: %ld); wrong only for some 2 <= n < d without the side condition: %ld; hang with n but only disagree with d+1: %ld\n", oneFewer, oneFewerDis, oneFewerHang, smallFail, hangOnlyDis);
  return bad ? 2 : 0;
}
