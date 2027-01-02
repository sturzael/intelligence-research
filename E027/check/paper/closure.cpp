// Complete search for a fixed d, a fixed maximal chain of guards and two machine counts small, big.
// It covers every phase allowed by the paper's R1-R4 (any number of rounds, any round labels) and every endless schedule.
// Question 1: can two machines disagree with `big` machines but never with `small`?
// Question 2: can a machine wait for ever with `big` machines while `small` machines always agree and always decide?
// Question 3: as 2, without asking that `small` machines agree (termination on its own).
// usage: closure d small big mode guard guard ...   guard = num/den:pred   mode: all | rt (no round with min and all=)
#include "engine.hpp"
typedef unsigned __int128 u128;

struct Label { bool uf; vector<pair<int, int>> th; };

// a larger tile set allows every outcome of a smaller one, so only the maximal ones matter
vector<int> top(const vector<int>& ts) {
  vector<int> r;
  for (int t : ts) { bool ok = true; for (int u : ts) if (u != t && (t & u) == t) { ok = false; break; } if (ok) r.push_back(t); }
  return r;
}

struct Size {                                     // everything that depends on the number of machines
  int n, K;
  Engine e;
  vector<pair<int, int>> codes;                   // (zeros, ones) held in a field, the rest blank
  vector<int> idx;                                // engine code -> index
  explicit Size(int n_) : n(n_), e(n_) {
    idx.assign((n + 1) * (n + 1), -1);
    for (int a = 0; a <= n; a++) for (int b = 0; a + b <= n; b++) { idx[e.code(a, b)] = codes.size(); codes.push_back({a, b}); }
    K = codes.size();
    if (K > 128) { puts("too many machines"); exit(2); }
  }
  int full(int x) const { return idx[e.code(n - x, x)]; }
  vector<int> tiles(int c, const vector<Guard>& gs, const Label& l) const {
    Round r; r.send = INP; r.uf = l.uf; r.th = l.th;
    vector<int> which, res;
    for (size_t i = 0; i < gs.size(); i++) { r.ins.push_back({gs[i], 2}); which.push_back(i); }
    e.tiles(r, which, codes[c].first, codes[c].second, res);
    return top(res);
  }
};

typedef vector<u128> Hop;                         // code -> set of codes
typedef vector<int> End;                          // code -> options (dec: 4 bits of value sets, bit 4 = can stay blank; inp: 8 bits of tile sets)

int maximal(int mask) {
  int r = 0;
  for (int t = 1; t < 8; t++) if (mask >> t & 1) {
    bool ok = true;
    for (int u = 1; u < 8; u++) if ((mask >> u & 1) && u != t && (t & u) == t) ok = false;
    if (ok) r |= 1 << t;
  }
  return r;
}
int tile3(int T) { return (T >> 2 & 1) | (T >> 5 & 1) << 1 | (T >> 8 & 1) << 2; }   // engine single tile set -> bits {0,1,blank}
int tile9(int t3) { return (t3 & 1) << 2 | (t3 >> 1 & 1) << 5 | (t3 >> 2 & 1) << 8; }

Hop hopOf(Size& s, const Guard& g, const Label& l) {
  Hop h(s.K, 0);
  for (int c = 0; c < s.K; c++)
    for (int T : s.tiles(c, {g}, l))
      for (auto& o : s.e.outcomes(false, 3, 0, T, 0, 0)) h[c] |= (u128)1 << s.idx[o.c1];
  return h;
}
End decEnd(Size& s, const Guard& g, const Label& l) {
  End r(s.K, 0);
  for (int c = 0; c < s.K; c++)
    for (int T : s.tiles(c, {g}, l)) {
      for (auto& o : s.e.outcomes(false, 2, 0, T, 0, 0)) r[c] |= 1 << o.used;
      if (tile3(T) & 4) r[c] |= 16;
    }
  return r;
}
End inpEnd(Size& s, const Guard& g, const Label& l) {
  End r(s.K, 0);
  for (int c = 0; c < s.K; c++) { for (int T : s.tiles(c, {g}, l)) r[c] |= 1 << tile3(T); r[c] = maximal(r[c]); }
  return r;
}
End prepend(const Hop& h, const End& e, bool inp) {
  End r(h.size(), 0);
  for (size_t c = 0; c < h.size(); c++) { for (size_t k = 0; k < h.size(); k++) if (h[c] >> k & 1) r[c] |= e[k]; if (inp) r[c] = maximal(r[c]); }
  return r;
}

const int NS = 2;
typedef array<Hop, NS> Hop2;
typedef array<End, NS> End2;
struct Rel2 { array<vector<u64>, NS> agr, term; auto operator<=>(const Rel2&) const = default; };

int main(int argc, char** argv) {
  if (argc < 6) { puts("usage: closure d small big all|rt guards"); return 1; }
  int d = atoi(argv[1]), lo = atoi(argv[2]), hi = atoi(argv[3]);
  bool rt = string(argv[4]) == "rt";
  vector<Guard> G;
  for (int i = 5; i < argc; i++) {
    int a, b; char p[8];
    if (sscanf(argv[i], "%d/%d:%7s", &a, &b, p) != 3) return 1;
    string q = p;
    G.push_back({a, b, q == "any" ? ANY : q == "smor" ? SMOR : q == "min" ? MIN : ALL});
    int k = a * d;                                 // the share must fit d, halved for smor
    if (k % b || (q == "smor" && (k / b) % 2)) { puts("share does not fit d"); return 1; }
  }
  auto below = [&](const Guard& g, const Guard& h) { return g.num * h.den <= h.num * g.den && (g.pred == ANY || g.pred == h.pred || h.pred == ALL); };
  for (auto& g : G) for (auto& h : G) if (!below(g, h) && !below(h, g)) { puts("guards are not a chain"); return 1; }
  vector<Guard> E;                                // guards usable on fields other than inp (R3)
  for (auto& g : G) if (g.pred == ANY || g.pred == ALL) E.push_back(g);
  auto labels = [&](const vector<Guard>& gs) {     // (L3): a promised share is a guard's share, and every guard of the round has share 0 or that one
    vector<Label> r;
    set<pair<int, int>> ths;
    for (auto& g : G) { int q = __gcd(g.num, g.den); ths.insert({g.num / q, g.den / q}); }
    for (int uf = 0; uf < 2; uf++) {
      r.push_back({uf == 1, {}});
      for (auto& c : ths) {
        bool ok = true;
        for (auto& g : gs) ok = ok && (g.num == 0 || g.num * c.second == c.first * g.den);
        if (ok) r.push_back({uf == 1, {c}});
      }
    }
    return r;
  };
  vector<Size> S; S.emplace_back(lo); S.emplace_back(hi);

  // closures: hops, stems, branches
  auto hops = [&](const vector<Guard>& gs) {
    set<Hop2> r;
    for (auto& g : gs) for (auto& l : labels({g})) r.insert(Hop2{hopOf(S[0], g, l), hopOf(S[1], g, l)});
    return vector<Hop2>(r.begin(), r.end());
  };
  vector<Hop2> first = hops(G), later = hops(E);
  typedef array<vector<u128>, NS> Stem;           // x -> set of codes
  set<Stem> stems; vector<Stem> todo;
  for (auto& h : first) {
    Stem s;
    for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) s[k].push_back(h[k][S[k].full(x)]);
    if (stems.insert(s).second) todo.push_back(s);
  }
  while (!todo.empty()) {
    Stem s = todo.back(); todo.pop_back();
    for (auto& h : later) {
      Stem r;
      for (int k = 0; k < NS; k++) for (u128 m : s[k]) { u128 o = 0; for (int c = 0; c < S[k].K; c++) if (m >> c & 1) o |= h[k][c]; r[k].push_back(o); }
      if (stems.insert(r).second) todo.push_back(r);
    }
  }
  auto ends = [&](const vector<Guard>& gs, bool inp) {
    set<End2> r;
    for (auto& g : gs) for (auto& l : labels({g})) r.insert(inp ? End2{inpEnd(S[0], g, l), inpEnd(S[1], g, l)} : End2{decEnd(S[0], g, l), decEnd(S[1], g, l)});
    return r;
  };
  auto closeEnds = [&](bool inp) {
    set<End2> r = ends(E, inp); vector<End2> t(r.begin(), r.end());
    while (!t.empty()) {
      End2 e = t.back(); t.pop_back();
      for (auto& h : later) { End2 q{prepend(h[0], e[0], inp), prepend(h[1], e[1], inp)}; if (r.insert(q).second) t.push_back(q); }
    }
    return vector<End2>(r.begin(), r.end());
  };
  vector<End2> I = closeEnds(true), D = closeEnds(false);
  auto rootEnds = [&](const vector<End2>& es, bool inp) {  // branches that start from the inputs themselves
    set<End2> r = ends(G, inp);
    for (auto& e : es) for (auto& h : first) r.insert(End2{prepend(h[0], e[0], inp), prepend(h[1], e[1], inp)});
    // only codes without blanks matter here
    for (int once = 1; once; once--) {
      set<End2> q;
      for (End2 e : r) { for (int k = 0; k < NS; k++) { vector<char> use(S[k].K, 0); for (int x = 0; x <= S[k].n; x++) use[S[k].full(x)] = 1; for (int c = 0; c < S[k].K; c++) if (!use[c]) e[k][c] = 0; } q.insert(e); }
      r = q;
    }
    return vector<End2>(r.begin(), r.end());
  };
  vector<End2> I0 = rootEnds(I, true), D0 = rootEnds(D, false);

  // tables: effect of a tile set for inp on the inputs
  array<vector<vector<u64>>, NS> inpA, inpT;       // [size][t3][x] -> x' mask ; [size][t3][2x+b] -> (x',b') mask
  for (int k = 0; k < NS; k++) {
    int n = S[k].n;
    inpA[k].assign(8, vector<u64>(n + 1, 0)); inpT[k].assign(8, vector<u64>(2 * n + 2, 0));
    for (int t = 1; t < 8; t++) for (int x = 0; x <= n; x++) {
      for (auto& o : S[k].e.outcomes(false, 1, 0, tile9(t), x, 0)) inpA[k][t][x] |= 1ull << o.x;
      for (int b = 0; b < 2; b++) if (b ? x > 0 : x < n)
        for (auto& o : S[k].e.outcomes(true, 1, 0, tile9(t), x, b)) inpT[k][t][2 * x + b] |= 1ull << (2 * o.x + o.b);
    }
  }
  auto optA = [&](int k, int mask, int x) { u64 r = 0; for (int t = 1; t < 8; t++) if (mask >> t & 1) r |= inpA[k][t][x]; return r; };
  auto optT = [&](int k, int mask, int s) { u64 r = 0; for (int t = 1; t < 8; t++) if (mask >> t & 1) r |= inpT[k][t][s]; return r; };
  auto spreadUsed = [](u64 xs, int used) { u64 r = 0; for (u64 m = xs; m; m &= m - 1) r |= (u64)(used & 15) << (4 * __builtin_ctzll(m)); return r; };

  // effect of each input branch, from each code of the field it starts from
  typedef array<vector<vector<u64>>, NS> Upd;      // [size][x or 2x+b][code]
  vector<Upd> IA, IT;
  for (auto& i : I) {
    Upd a, t;
    for (int k = 0; k < NS; k++) {
      a[k].assign(S[k].n + 1, vector<u64>(S[k].K)); t[k].assign(2 * S[k].n + 2, vector<u64>(S[k].K));
      for (int c = 0; c < S[k].K; c++) { for (int x = 0; x <= S[k].n; x++) a[k][x][c] = optA(k, i[k][c], x); for (int s = 0; s < 2 * S[k].n + 2; s++) t[k][s][c] = optT(k, i[k][c], s); }
    }
    IA.push_back(a); IT.push_back(t);
  }
  set<Rel2> rels;
  typedef array<vector<uint8_t>, NS> Table;        // [size][x, code of the input branch] -> what the decision branch can do
  set<Table> tables;
  auto blank = [&]() { Rel2 r; for (int k = 0; k < NS; k++) { r.agr[k].assign(S[k].n + 1, 0); r.term[k].assign(2 * S[k].n + 2, 0); } return r; };
  const int KEEP = 1 << 4;                         // inp option "nobody writes": tile set {blank}
  const int SILENT = 1 | 16;                       // dec option "nobody decides"
  // x -> set of (code for the input branch, code for the decision branch), combined with the branches
  auto addProduct = [&](auto&& pairs, const End2* ei, const End2* ed) {
    Rel2 r = blank();
    for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++)
      pairs(k, x, [&](int c1, int c2) {
        int i = ei ? (*ei)[k][c1] : KEEP, q = ed ? (*ed)[k][c2] : SILENT;
        r.agr[k][x] |= spreadUsed(optA(k, i, x), q);
        if (q & 16) for (int b = 0; b < 2; b++) if (b ? x > 0 : x < S[k].n) r.term[k][2 * x + b] |= optT(k, i, 2 * x + b);
      });
    rels.insert(r);
  };
  // separate rounds (or one end only), from the inputs
  auto rootPair = [&](int k, int x, auto&& f) { f(S[k].full(x), S[k].full(x)); };
  addProduct(rootPair, nullptr, nullptr);
  for (auto& i : I0) addProduct(rootPair, &i, nullptr);
  for (auto& q : D0) addProduct(rootPair, nullptr, &q);
  for (auto& i : I0) for (auto& q : D0) addProduct(rootPair, &i, &q);
  // separate rounds after a stem (one-ended phases are already covered above)
  for (auto& s : stems) for (auto& q : D) {
    Table M;
    for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) for (int c = 0; c < S[k].K; c++) M[k].push_back(s[k][x] >> c & 1 ? q[k][c] : 0);
    tables.insert(M);
  }
  size_t apart = rels.size();

  // one round that fills two fields
  struct Fork { array<vector<vector<int>>, NS> T; auto operator<=>(const Fork&) const = default; };   // [size][code] -> tile sets
  auto forks = [&](const vector<Guard>& gs, bool root) {
    set<Fork> r;
    for (auto& g : gs) for (auto& h : gs) {
      if (rt && ((g.pred == MIN && h.pred == ALL) || (g.pred == ALL && h.pred == MIN))) continue;
      for (auto& l : labels({g, h})) {
        Fork f;
        for (int k = 0; k < NS; k++) {
          f.T[k].resize(S[k].K);
          for (int c = 0; c < S[k].K; c++) if (!root || S[k].codes[c].first + S[k].codes[c].second == S[k].n) f.T[k][c] = S[k].tiles(c, {g, h}, l);
        }
        r.insert(f);
      }
    }
    return vector<Fork>(r.begin(), r.end());
  };
  vector<Fork> F0 = forks(G, true), F1 = forks(E, false);
  // the tile sets reachable from x ones, for each stem (or from the inputs) and fork
  typedef array<vector<vector<int>>, NS> Heads;    // [size][x] -> tile sets
  set<Heads> heads;
  auto head = [&](auto&& codesOf, const Fork& f) {
    Heads h;
    for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) {
      set<int> t; codesOf(k, x, [&](int c) { t.insert(f.T[k][c].begin(), f.T[k][c].end()); });
      h[k].push_back(top(vector<int>(t.begin(), t.end())));
    }
    heads.insert(h);
  };
  for (auto& f : F0) head([&](int k, int x, auto&& g) { g(S[k].full(x)); }, f);
  for (auto& s : stems) for (auto& f : F1) head([&](int k, int x, auto&& g) { for (int c = 0; c < S[k].K; c++) if (s[k][x] >> c & 1) g(c); }, f);
  fprintf(stderr, "hops %zu/%zu stems %zu inp-branches %zu (root %zu) dec-branches %zu (root %zu) forks %zu/%zu heads %zu, relations so far %zu\n",
          first.size(), later.size(), stems.size(), I.size(), I0.size(), D.size(), D0.size(), F0.size(), F1.size(), heads.size(), apart);

  for (auto& h : heads) {
    // both ends at once
    { Rel2 r = blank();
      for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) for (int T : h[k][x]) {
        for (auto& o : S[k].e.outcomes(false, 1, 2, T, x, 0)) r.agr[k][x] |= 1ull << (4 * o.x + o.used);
        for (int b = 0; b < 2; b++) if (b ? x > 0 : x < S[k].n)
          for (auto& o : S[k].e.outcomes(true, 1, 2, T, x, b)) r.term[k][2 * x + b] |= 1ull << (2 * o.x + o.b);
      }
      rels.insert(r); }
    // new input at once, decision later
    { array<vector<set<array<int, 2>>>, NS> A; array<vector<set<array<int, 2>>>, NS> B;
      for (int k = 0; k < NS; k++) { A[k].resize(S[k].n + 1); B[k].resize(2 * S[k].n + 2);
        for (int x = 0; x <= S[k].n; x++) for (int T : h[k][x]) {
          for (auto& o : S[k].e.outcomes(false, 1, 3, T, x, 0)) A[k][x].insert({o.x, S[k].idx[o.c2]});
          for (int b = 0; b < 2; b++) if (b ? x > 0 : x < S[k].n)
            for (auto& o : S[k].e.outcomes(true, 1, 3, T, x, b)) B[k][2 * x + b].insert({2 * o.x + o.b, S[k].idx[o.c2]});
        } }
      for (auto& q : D) { Rel2 r = blank();
        for (int k = 0; k < NS; k++) {
          for (int x = 0; x <= S[k].n; x++) for (auto& [y, c] : A[k][x]) r.agr[k][x] |= (u64)(q[k][c] & 15) << (4 * y);
          for (int s = 0; s < 2 * S[k].n + 2; s++) for (auto& [y, c] : B[k][s]) if (q[k][c] & 16) r.term[k][s] |= 1ull << y;
        }
        rels.insert(r); } }
    // decision at once, new input later
    { array<vector<set<array<int, 2>>>, NS> A; array<vector<set<int>>, NS> B;
      for (int k = 0; k < NS; k++) { A[k].resize(S[k].n + 1); B[k].resize(S[k].n + 1);
        for (int x = 0; x <= S[k].n; x++) for (int T : h[k][x]) {
          int U = 0;                               // engine wants (ephemeral, dec) as (c1, c2); here the tile is (inp branch, dec)
          U = T;
          for (auto& o : S[k].e.outcomes(false, 3, 2, U, 0, 0)) A[k][x].insert({S[k].idx[o.c1], o.used});
          for (auto& o : S[k].e.outcomes(true, 3, 2, U, 0, 0)) B[k][x].insert(S[k].idx[o.c1]);
        } }
      for (auto& i : I) { Rel2 r = blank();
        for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) {
          for (auto& [c, u] : A[k][x]) r.agr[k][x] |= spreadUsed(optA(k, i[k][c], x), 1 << u);
          for (int b = 0; b < 2; b++) if (b ? x > 0 : x < S[k].n) for (int c : B[k][x]) r.term[k][2 * x + b] |= optT(k, i[k][c], 2 * x + b);
        }
        rels.insert(r); } }
    // both later: first merge with the decision branch, and keep each table only once
    { array<vector<vector<u128>>, NS> A;           // [size][x][code of input branch] -> codes of decision branch
      for (int k = 0; k < NS; k++) { A[k].assign(S[k].n + 1, vector<u128>(S[k].K, 0));
        for (int x = 0; x <= S[k].n; x++) for (int T : h[k][x])
          for (auto& o : S[k].e.outcomes(false, 3, 3, T, 0, 0)) A[k][x][S[k].idx[o.c1]] |= (u128)1 << S[k].idx[o.c2]; }
      for (auto& q : D) {
        Table M;
        for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) for (int c1 = 0; c1 < S[k].K; c1++) {
          int o = 0; u128 m = A[k][x][c1];
          for (int c2 = 0; m; c2++, m >>= 1) if (m & 1) o |= q[k][c2];
          M[k].push_back(o);
        }
        tables.insert(M);
      } }
  }
  for (auto& M : tables) for (size_t i = 0; i < I.size(); i++) {
    Rel2 r = blank();
    for (int k = 0; k < NS; k++) for (int x = 0; x <= S[k].n; x++) for (int c = 0; c < S[k].K; c++) {
      int o = M[k][x * S[k].K + c];
      if (!o) continue;
      r.agr[k][x] |= spreadUsed(IA[i][k][x][c], o);
      if (o & 16) for (int b = 0; b < 2; b++) if (b ? x > 0 : x < S[k].n) r.term[k][2 * x + b] |= IT[i][k][2 * x + b][c];
    }
    rels.insert(r);
  }
  fprintf(stderr, "different phases: %zu\n", rels.size());

  if (getenv("DUMP")) {                            // for the cross-check with random phases
    for (auto& r : rels) { for (int k = 0; k < NS; k++) { for (u64 v : r.agr[k]) printf("%llx,", (unsigned long long)v); for (u64 v : r.term[k]) printf("%llx,", (unsigned long long)v); } puts(""); }
    return 0;
  }

  // keep only phases that are useful for a violation: as little as possible with few machines, as much as possible with many
  struct Cut { vector<u64> small, big; bool operator<(const Cut& o) const { return tie(small, big) < tie(o.small, o.big); } };
  auto best = [&](auto&& view) {
    set<Cut> s; for (auto& r : rels) s.insert(view(r));
    map<vector<u64>, vector<vector<u64>>> by;      // group by the small part, keep maximal big parts
    for (auto& c : s) by[c.small].push_back(c.big);
    auto sub = [](const vector<u64>& a, const vector<u64>& b) { for (size_t i = 0; i < a.size(); i++) if (a[i] & ~b[i]) return false; return true; };
    vector<Cut> out;
    for (auto& [sm, bs] : by) for (auto& b : bs) { bool ok = true; for (auto& c : bs) if (c != b && sub(b, c)) { ok = false; break; } if (ok) out.push_back({sm, b}); }
    vector<Cut> fin;
    for (auto& a : out) { bool ok = true; for (auto& c : out) if ((c.small != a.small || c.big != a.big) && sub(c.small, a.small) && sub(a.big, c.big)) { ok = false; break; } if (ok) fin.push_back(a); }
    return fin;
  };
  auto joinv = [](vector<u64> a, const vector<u64>& b) { a.insert(a.end(), b.begin(), b.end()); return a; };
  auto stepA = [&](int n, u64 X, const u64* rel) { u64 o = 0; for (int x = 0; x <= n; x++) for (int q = 0; q < 4; q++) if (X >> (4 * x + q) & 1) for (u64 m = rel[x]; m; m &= m - 1) { int e = __builtin_ctzll(m); o |= 1ull << (e | q); } return o; };
  auto stepT = [&](u64 X, const u64* rel) { u64 o = 0; for (; X; X &= X - 1) o |= rel[__builtin_ctzll(X)]; return o; };
  int n0 = S[0].n, n1 = S[1].n;

  { // question 1
    auto cut = best([&](const Rel2& r) { return Cut{r.agr[0], r.agr[1]}; });
    set<pair<u64, u64>> seen; vector<pair<u64, u64>> q{{S[0].e.startA(), S[1].e.startA()}}; seen.insert(q[0]); bool bad = false;
    for (size_t i = 0; i < q.size() && !bad; i++) for (auto& c : cut) {
      u64 a = stepA(n0, q[i].first, c.small.data()); if (a & S[0].e.clash()) continue;
      u64 b = stepA(n1, q[i].second, c.big.data()); if (b & S[1].e.clash()) { bad = true; break; }
      if (seen.insert({a, b}).second) q.push_back({a, b});
    }
    printf("disagree with %d but never with %d: %s   (%zu useful phases, %zu situations)\n", hi, lo, bad ? "POSSIBLE" : "impossible", cut.size(), q.size());
  }
  for (int alone = 0; alone < 2; alone++) { // questions 2 and 3
    auto cut = best([&](const Rel2& r) { return Cut{alone ? r.term[0] : joinv(r.agr[0], r.term[0]), r.term[1]}; });
    typedef array<u64, 3> St; set<St> seen; vector<St> q{{alone ? 0 : S[0].e.startA(), S[0].e.startT(), S[1].e.startT()}}; seen.insert(q[0]); bool bad = false;
    for (size_t i = 0; i < q.size() && !bad; i++) for (auto& c : cut) {
      u64 a = 0; if (!alone) { a = stepA(n0, q[i][0], c.small.data()); if (a & S[0].e.clash()) continue; }
      u64 h = stepT(q[i][1], c.small.data() + (alone ? 0 : n0 + 1)), b = stepT(q[i][2], c.big.data());
      if (!b) continue;
      if (!h) { bad = true; break; }
      if (seen.insert({a, h, b}).second) q.push_back({a, h, b});
    }
    printf("wait for ever with %d while %d machines always decide%s: %s   (%zu useful phases, %zu situations)\n", hi, lo, alone ? " (agreement ignored)" : " and agree", bad ? "POSSIBLE" : "impossible", cut.size(), q.size());
  }
}
