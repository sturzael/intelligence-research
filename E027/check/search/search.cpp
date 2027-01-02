// Exhaustive search for a counterexample: an algorithm in the language that behaves badly with n machines and well with m machines.
//   mode agree: n can disagree, m cannot.                            (claim 1 with m = d+1)
//   mode cons : n can hang,     m can neither hang nor disagree.     (claim 2 with m = d+1)
//   mode term : n can hang,     m cannot hang.                       (which size is enough for termination alone?)
//   mode consd: n can disagree, m can neither hang nor disagree.     (with cons: is m alone enough for both properties together?)
// It covers every stem length, every path length and every sequence of phases, because each ingredient is closed under adding one more legal round
// until nothing new appears. Two ingredients that behave the same at both sizes are kept once. With pruning on, an ingredient is also dropped when
// another one lets m do no more and lets n do no less: everything built later only gets worse for m / better for n when that one is used instead.
#include "simple.hpp"
#include <immintrin.h>

enum Mode { AGREE, CONS, TERM, CONSD };
static Mode modeOf(const string& s) { return s == "agree" ? AGREE : s == "cons" ? CONS : s == "term" ? TERM : s == "consd" ? CONSD : throw runtime_error("mode?"); }
static bool PRUNE = true; static int VERB = 1;
static double now() { static auto t0 = chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }

// A set of keys. A key is small-part bits followed by the complement of the large-part bits, so "x is a subset of y" means "x is at least as good a breaker as y".
struct Front {
  int W = 0; vector<vector<u64>> k; vector<int> tag; unordered_set<string> seen; vector<char>* alive = nullptr; u64 offered = 0;
  static bool sub(const u64* a, const u64* b, int W) { // a subset of b
    int i = 0;
    for (; i + 8 <= W; i += 8) if (_mm512_test_epi64_mask(_mm512_andnot_si512(_mm512_loadu_si512(b + i), _mm512_loadu_si512(a + i)), _mm512_set1_epi64(-1))) return false;
    for (; i < W; i++) if (a[i] & ~b[i]) return false;
    return true; }
  bool covered(const vector<u64>& x) {
#ifdef PLANT_BUG_PRUNE
    if (PRUNE) { for (auto& y : k) { int differ = 0; for (int i = 0; i < W; i++) differ += __builtin_popcountll(x[i] & ~y[i]); if (differ <= 2) return true; } return false; }   // planted bug: two stray bits are ignored
#endif
    if (!PRUNE) return seen.count(string((const char*)x.data(), x.size() * 8));
    for (size_t i = 0; i < k.size(); i++) if (sub(k[i].data(), x.data(), W)) { if (i) { size_t j = i / 2; swap(k[i], k[j]); swap(tag[i], tag[j]); } return true; }
    return false; }
  // returns true if x is new; then it is stored with this tag
  bool add(const vector<u64>& x, int t) { offered++; W = x.size(); if (covered(x)) return false;
    if (!PRUNE) { seen.insert(string((const char*)x.data(), x.size() * 8)); k.push_back(x); tag.push_back(t); return true; }
    for (size_t i = 0; i < k.size();) if (sub(x.data(), k[i].data(), W)) { if (alive) (*alive)[tag[i]] = 0; k[i].swap(k.back()); k.pop_back(); tag[i] = tag.back(); tag.pop_back(); } else i++;
    k.push_back(x); tag.push_back(t); return true; }
  size_t size() const { return k.size(); }
};
// builds keys byte by byte or field by field
struct Key { vector<u64> w; int pos = 0;
  void put(u64 v, int bits) { if (!bits) return; int o = pos & 63; if (o == 0) w.push_back(0); w.back() |= v << o; if (o + bits > 64) w.push_back(v >> (64 - o)); pos += bits; }
  void bytes(const u8* p, int n, bool flip) { for (int i = 0; i < n; i++) put(flip ? (u8)~p[i] : p[i], 8); } };

struct Sig { vector<u8> v[2]; int round; int next; };                                   // what a chain of rounds does, at both sizes; provenance: first round (or last, for stems), rest
struct Lev { u8 m[2][16][5]; };                                                          // [size][source][level] -> menus for the input. source = menu 1..7 after a stem, or old number of ones
struct Phase { Rel r[2]; int type, stem, x, y, z; };                                     // provenance, see build()

static bool SIMPLE = false;                                                              // which of the two constructions of the all-sizes system to use
static const Size& everySize(int d) { static map<int, Size> c; auto it = c.find(d); if (it == c.end()) it = c.emplace(d, SIMPLE ? allSizesSimple(d) : allSizes(d)).first; return it->second; }
struct Search {
  int d; Mode mode; Size Z[2]; vector<Guard> chainG; u8 track[2];
  vector<Round> Rin, Roff; vector<Fork> Fin, Foff;
  vector<vector<u8>> famOff[2];                                                          // [size][round][x]
  vector<Sig> A, B, AI, BI, ST; vector<int> fA, fB, fAI, fBI, fST;                        // paths to input / decision (from a later field; from the inputs), stems; f* = those kept
  vector<Phase> P; map<string, u64> stat;
  Search(int d_, int m, int n, Mode mo, vector<Guard> G) : d(d_), mode(mo), Z{Size(d_, m), n ? Size(d_, n) : everySize(d_)}, chainG(G) {   // n = 0: every size at once
    track[0] = mo == AGREE ? 15 : mo == TERM ? 16 : 31; track[1] = mo == AGREE || mo == CONSD ? 15 : 16; }

  void rounds() {
    auto nets = [&] { vector<Net> w; for (int h = -1; h < d; h++) for (int s = 0; s < 2; s++) w.push_back({h, s}); return w; }();
    for (int on = 0; on < 2; on++) {
      Front f; vector<Round> all; 
      for (auto w : nets) for (auto g : chainG) if (fits(d, on, w, g)) { Round r{w, g}; Key k;
        for (int i = 0; i < 2; i++) { vector<u8> t; if (on) for (int x : Z[i].inputComp) t.push_back(Z[i].fam(r, x)); else { t.resize(Z[i].C); Z[i].famOf(r, t.data()); } k.bytes(t.data(), t.size(), i); }
        all.push_back(r); f.add(k.w, all.size() - 1); }
      vector<int> keep = f.tag; sort(keep.begin(), keep.end()); for (int i : keep) (on ? Rin : Roff).push_back(all[i]);
      stat[on ? "rounds on inputs, all" : "rounds later, all"] = all.size();
      Front g; vector<Fork> fo;
      for (auto w : nets) for (auto a : chainG) for (auto b : chainG) if (fits(d, on, w, a) && fits(d, on, w, b)) { Fork q{w, a, b}; Key k;
        for (int i = 0; i < 2; i++) { vector<int> src; if (on) src = Z[i].inputComp; else { src.resize(Z[i].C); iota(src.begin(), src.end(), 0); }
          for (int x : src) { array<u64, 8> t{}; for (int m : Z[i].jfam(q, x)) for (int s = m; s; s = (s - 1) & m) t[s >> 6] |= 1ull << (s & 63);   // closed under subsets
            for (u64 v : t) k.put(i ? ~v : v, 64); } }
        fo.push_back(q); g.add(k.w, fo.size() - 1); }
      keep = g.tag; sort(keep.begin(), keep.end()); for (int i : keep) (on ? Fin : Foff).push_back(fo[i]);
      stat[on ? "forks on inputs, all" : "forks later, all"] = fo.size();
    }
    for (int i = 0; i < 2; i++) for (auto r : Roff) { vector<u8> t(Z[i].C); Z[i].famOf(r, t.data()); famOff[i].push_back(t); }
  }
  u8 cut(int i, u8 F) const { return (Z[i].dec(F) & track[i]); }

  // paths: close {last round} under "one more round in front"
  void paths(bool toDec, vector<Sig>& S, vector<int>& keep) {
    Front f; vector<char> alive; f.alive = &alive;
    auto offer = [&](Sig s) { Key k; for (int i = 0; i < 2; i++) k.bytes(s.v[i].data(), s.v[i].size(), i); alive.push_back(1); S.push_back(s); if (!f.add(k.w, S.size() - 1)) { S.pop_back(); alive.pop_back(); } };
    for (size_t r = 0; r < Roff.size(); r++) { Sig s; s.round = r; s.next = -1; for (int i = 0; i < 2; i++) { s.v[i] = famOff[i][r]; if (toDec) for (auto& t : s.v[i]) t = cut(i, t); } offer(s); }
#ifdef PLANT_BUG_SHORT
    size_t stop = S.size();                                                              // planted bug: paths of at most two rounds
#else
    size_t stop = ~0ull;
#endif
    for (size_t q = 0; q < S.size() && q < stop; q++) if (alive[q]) for (size_t r = 0; r < Roff.size(); r++) { Sig s; s.round = r; s.next = q;
      for (int i = 0; i < 2; i++) { s.v[i].resize(Z[i].C); Z[i].prefix(famOff[i][r].data(), S[q].v[i].data(), s.v[i].data()); } offer(s); }
    for (size_t q = 0; q < S.size(); q++) if (alive[q]) keep.push_back(q);
  }
  // paths that start at the inputs themselves (for `apart` without a stem): signature on the n+1 possible inputs only
  void inputPaths(bool toDec, const vector<Sig>& T, const vector<int>& tk, vector<Sig>& S, vector<int>& keep) {
    Front f;
    for (size_t r = 0; r < Rin.size(); r++) for (int t = -1; t < (int)tk.size(); t++) { Sig s; s.round = r; s.next = t < 0 ? -1 : tk[t];
      Key k; for (int i = 0; i < 2; i++) { for (int x : Z[i].inputComp) { u8 F = Z[i].fam(Rin[r], x), o = 0;
          if (t < 0) o = toDec ? cut(i, F) : F; else for (int M : maxTab()[F]) for (int z : Z[i].in[M]) o |= T[tk[t]].v[i][z];
          s.v[i].push_back(o); } k.bytes(s.v[i].data(), s.v[i].size(), i); }
      if (f.add(k.w, S.size())) S.push_back(s); }
    keep = f.tag;
  }
  void stems() {
    Front f; vector<char> alive; f.alive = &alive;
    auto offer = [&](Sig s) { Key k; for (int i = 0; i < 2; i++) k.bytes(s.v[i].data(), s.v[i].size(), i); alive.push_back(1); ST.push_back(s); if (!f.add(k.w, ST.size() - 1)) { ST.pop_back(); alive.pop_back(); } };
    vector<array<array<u8, 8>, 2>> G(Roff.size()); for (size_t r = 0; r < Roff.size(); r++) for (int i = 0; i < 2; i++) for (int M = 0; M < 8; M++) { u8 o = 0; for (int z : Z[i].in[M]) o |= famOff[i][r][z]; G[r][i][M] = o; }
    for (size_t r = 0; r < Rin.size(); r++) { Sig s; s.round = r; s.next = -1; for (int i = 0; i < 2; i++) for (int x : Z[i].inputComp) s.v[i].push_back(Z[i].fam(Rin[r], x)); offer(s); }
    for (size_t q = 0; q < ST.size(); q++) if (alive[q]) for (size_t r = 0; r < Roff.size(); r++) { Sig s; s.round = r; s.next = q;
      for (int i = 0; i < 2; i++) for (u8 F : ST[q].v[i]) { u8 o = 0; for (int M : maxTab()[F]) o |= G[r][i][M]; s.v[i].push_back(o); } offer(s); }
    for (size_t q = 0; q < ST.size(); q++) if (alive[q]) fST.push_back(q);
  }

  // ---- splits ----
  // joint menus a fork offers, for a source: one input composition, or any composition a menu can lead to
  vector<int> joint(int i, Fork f, const vector<int>& src) { set<int> s; for (int x : src) for (int m : Z[i].jfam(f, x)) s.insert(m);
    vector<int> o; for (int m : s) { bool top = true; for (int k : s) if (k != m && (m & ~k) == 0) top = false; if (top) o.push_back(m); } return o; }
  map<pair<int, int>, vector<u8>> ppb[2];                                                // (J, b) -> for each composition of y, decision bits
  const vector<u8>& PPB(int i, int m, int b) { auto& v = ppb[i][{m, b}]; if (v.empty()) { const JInfo& J = Z[i].J(m); v.assign(Z[i].C, 0);
      for (int y = 0; y < Z[i].C; y++) { if (b < 0) v[y] = J.PND[y] | (J.PNU[y] ? 16 : 0); else for (int z = 0; z < Z[i].C; z++) if (has(J.PP[y], z)) v[y] |= 1 | B[b].v[i][z]; v[y] &= track[i]; } } return v; }

  vector<int> sources(int i, bool on, int q) { return on ? vector<int>{Z[i].inputComp[q]} : Z[i].in[q]; }
  struct YS { vector<array<vector<u8>, 2>> v; vector<array<int, 2>> from; vector<int> keep; }; // v[..][size][source*C+y] decision bits; from = {fork or -1, b or -1}
  // Everything up to, but not including, the path to the inputs.
  YS splits(bool on, bool fork) { YS S; Front f;
    auto lo = [&](bool on) { return on ? 0 : 1; }; auto hi = [&](int i, bool on) { return on ? Z[i].n + 1 : 8; };
    int nf = fork ? (on ? Fin.size() : Foff.size()) : 1;
    for (int q = 0; q < nf; q++) { vector<vector<int>> J[2]; if (fork) for (int i = 0; i < 2; i++) for (int s = 0; s < hi(i, on); s++) J[i].push_back(s < lo(on) ? vector<int>{} : joint(i, on ? Fin[q] : Foff[q], sources(i, on, s)));
      for (int t = -1; t < (int)fB.size(); t++) { int b = t < 0 ? -1 : fB[t]; array<vector<u8>, 2> v; Key k;
        for (int i = 0; i < 2; i++) { int C = Z[i].C; v[i].assign(hi(i, on) * C, 0);
          for (int s = lo(on); s < hi(i, on); s++) if (fork) for (int m : J[i][s]) { auto& w = PPB(i, m, b); for (int y = 0; y < C; y++) v[i][s * C + y] |= w[y]; }
            else for (int y : sources(i, on, s)) v[i][s * C + y] = (b < 0 ? 17 : (1 | B[b].v[i][y])) & track[i];
          for (size_t z = 0; z < v[i].size(); z++) k.put((i ? ~v[i][z] : v[i][z]) & 31, 5); }
        if (f.add(k.w, S.v.size())) { S.v.push_back(v); S.from.push_back({fork ? q : -1, b}); } } }
    S.keep = f.tag; stat[string(fork ? "fork" : "apart") + (on ? " on inputs" : " later") + " + decision path"] = S.keep.size(); return S; }

  vector<u64> relKey(const Rel* r) { Key k; for (int i = 0; i < 2; i++) { int N = Z[i].n + 1; u64 F = i ? ~0ull : 0;
      for (int s = 0; s < N; s++) { if (track[i] & 15) k.put((r[i].D[s] ^ F) & (N == 16 ? ~0ull : (1ull << 4 * N) - 1), 4 * N); if (track[i] & 16) for (int u = 0; u < 2; u++) if (Z[i].valid(s, u)) k.put((r[i].U[s][u] ^ (u32)F) & ((1ull << 2 * N) - 1), 2 * N); } } return k.w; }
  Front PF;
  void offerPhase(const Phase& p) { if (PF.add(relKey(p.r), P.size())) P.push_back(p); }
  Rel fromLev(int i, const array<array<u8, 5>, 16>& L) { Rel r; int N = Z[i].n + 1;
    for (int s = 0; s < N; s++) { for (int W = 0; W < 4; W++) r.D[s] |= (u64)Z[i].upd[s][L[s][W]] << (W * N); for (int u = 0; u < 2; u++) r.U[s][u] = Z[i].updp[s][u][L[s][4]]; } return r; }
  typedef array<array<array<u8, 5>, 16>, 2> AF;                                          // [size][source][level] menus for the input
  vector<u64> afKey(const AF& a, bool on) { Key k; for (int i = 0; i < 2; i++) for (int s = on ? 0 : 1; s < (on ? Z[i].n + 1 : 8); s++) for (int l = 0; l < 5; l++) if (track[i] >> l & 1) k.put((i ? ~a[i][s][l] : a[i][s][l]) & 255, 8); return k.w; }

  void build() {
    // input path + split, in the form [source][level] -> menus
    struct Tail { AF a; int type, y, pa; }; vector<Tail> T[2]; vector<int> kT[2];          // [on inputs?]
    typedef array<u64, 3> B3;
    auto bits = [&](const vector<u8>& v, int C, int cnt, int shift) { vector<array<B3, 8>> o(cnt); for (int s = 0; s < cnt; s++) for (int y = 0; y < C; y++) for (int l = 0; l < 8; l++) if (v[s * C + y] >> (l + shift) & 1) o[s][l][y >> 6] |= 1ull << (y & 63); return o; };
    vector<array<array<B3, 8>, 2>> ab; for (int a : fA) { array<array<B3, 8>, 2> t; for (int i = 0; i < 2; i++) t[i] = bits(A[a].v[i], Z[i].C, 1, 0)[0]; ab.push_back(t); }
    Front fT[2]; YS Y[2][2];
    for (int on = 0; on < 2; on++) for (int fork = 0; fork < 2; fork++) { if (on && !fork) continue;
      Y[on][fork] = splits(on, fork); auto& S = Y[on][fork];
      for (int q : S.keep) { vector<array<B3, 8>> yb[2]; int cnt[2]; for (int i = 0; i < 2; i++) { cnt[i] = on ? Z[i].n + 1 : 8; yb[i] = bits(S.v[q][i], Z[i].C, cnt[i], 0); }
        for (int a = fork ? 0 : -1; a < (int)fA.size(); a++) { Tail t; t.type = fork; t.y = q; t.pa = a < 0 ? -1 : fA[a]; memset(&t.a, 0, sizeof t.a);
          for (int i = 0; i < 2; i++) for (int s = on ? 0 : 1; s < cnt[i]; s++) for (int l = 0; l < 5; l++) { const B3& p = yb[i][s][l]; u8 o = 0;
            if (a < 0) o = (p[0] | p[1] | p[2]) ? 16 : 0; else for (int M = 1; M < 8; M++) { const B3& z = ab[a][i][M]; if ((p[0] & z[0]) | (p[1] & z[1]) | (p[2] & z[2])) o |= 1 << M; }
            t.a[i][s][l] = o; }
          if (fT[on].add(afKey(t.a, on), T[on].size())) T[on].push_back(t); } }
      kT[on] = fT[on].tag; }
    stat["split + both paths, later"] = kT[0].size(); stat["fork on inputs + both paths"] = kT[1].size();
    if (VERB > 1) fprintf(stderr, "  [%.1fs] tails %zu %zu\n", now(), kT[0].size(), kT[1].size());
    // the new input is written by the fork itself
    struct Dir { vector<Rel> r[2]; int f, b; }; vector<Dir> D[2]; Front fD[2];
    for (int on = 0; on < 2; on++) { auto& F = on ? Fin : Foff;
      for (size_t q = 0; q < F.size(); q++) for (int t = -1; t < (int)fB.size(); t++) { int b = t < 0 ? -1 : fB[t]; Dir e; e.f = q; e.b = b; Key k;
        for (int i = 0; i < 2; i++) { int N = Z[i].n + 1; e.r[i].resize(on ? 1 : 8);
          for (int src = on ? 0 : 1; src < (on ? 1 : 8); src++) { Rel& R = e.r[i][src];
            for (int s = 0; s < N; s++) for (int m : joint(i, F[q], sources(i, on, on ? s : src))) { const JInfo& J = Z[i].J(m);
              if (b < 0) { R.D[s] |= J.NND[s]; for (int u = 0; u < 2; u++) R.U[s][u] |= J.NNU[s][u]; }
              else { const DirB& X = dirb(i, m, b); R.D[s] |= X.D[s]; for (int u = 0; u < 2; u++) R.U[s][u] |= X.U[s][u]; } }
            if (!(track[i] & 15)) for (auto& v : R.D) v = 0;
            if (!(track[i] & 16)) for (auto& v : R.U) v[0] = v[1] = 0; } }
        for (int src = on ? 0 : 1; src < (on ? 1 : 8); src++) { Rel two[2] = {e.r[0][src], e.r[1][src]}; auto w = relKey(two); k.w.insert(k.w.end(), w.begin(), w.end()); }
        if (fD[on].add(k.w, D[on].size())) D[on].push_back(e); }
      stat[on ? "fork on inputs, writes the input" : "fork later, writes the input"] = fD[on].size(); }
    // put the stems in front
    Front fa; vector<pair<AF, array<int, 3>>> af;
    for (int st : fST) for (int t : kT[0]) { AF a; memset(&a, 0, sizeof a);
      for (int i = 0; i < 2; i++) for (int s = 0; s <= Z[i].n; s++) for (int M : maxTab()[ST[st].v[i][s]]) for (int l = 0; l < 5; l++) a[i][s][l] |= T[0][t].a[i][M][l];
      if (fa.add(afKey(a, true), af.size())) af.push_back({a, {0, st, t}}); }
    for (int t : kT[1]) if (fa.add(afKey(T[1][t].a, true), af.size())) af.push_back({T[1][t].a, {1, -1, t}});
    for (int x = -1; x < (int)fAI.size(); x++) for (int y = -1; y < (int)fBI.size(); y++) { AF a; memset(&a, 0, sizeof a);   // apart, straight from the inputs
      for (int i = 0; i < 2; i++) for (int s = 0; s <= Z[i].n; s++) { u8 m = x < 0 ? 16 : AI[fAI[x]].v[i][s], b = (y < 0 ? 17 : (1 | BI[fBI[y]].v[i][s])) & track[i]; for (int l = 0; l < 5; l++) if (b >> l & 1) a[i][s][l] = m; }
      if (fa.add(afKey(a, true), af.size())) af.push_back({a, {2, x < 0 ? -1 : fAI[x], y < 0 ? -1 : fBI[y]}}); }
    for (int q : fa.tag) { Phase p; auto& h = af[q]; for (int i = 0; i < 2; i++) p.r[i] = fromLev(i, h.first[i]); p.type = h.second[0]; p.stem = h.second[1]; p.x = h.second[2];
      if (p.type < 2) { auto& t = T[p.type][p.x]; p.type = p.type * 2 + t.type; p.x = Y[h.second[0]][t.type].from[t.y][0]; p.y = Y[h.second[0]][t.type].from[t.y][1]; p.z = t.pa; } // 0 stem+apart, 1 stem+fork, 3 fork on inputs
      else { p.type = 4; p.x = h.second[1]; p.y = h.second[2]; p.stem = -1; p.z = 0; }
      offerPhase(p); }
    for (int st : fST) for (int q : fD[0].tag) { Phase p; auto& e = D[0][q]; for (int i = 0; i < 2; i++) for (int s = 0; s <= Z[i].n; s++) for (int M : maxTab()[ST[st].v[i][s]]) { p.r[i].D[s] |= e.r[i][M].D[s]; for (int u = 0; u < 2; u++) p.r[i].U[s][u] |= e.r[i][M].U[s][u]; }
      p.type = 5; p.stem = st; p.x = e.f; p.y = e.b; p.z = -1; offerPhase(p); }
    for (int q : fD[1].tag) { Phase p; auto& e = D[1][q]; for (int i = 0; i < 2; i++) p.r[i] = e.r[i][0]; p.type = 6; p.stem = -1; p.x = e.f; p.y = e.b; p.z = -1; offerPhase(p); }
    stat["different phases kept"] = PF.size(); stat["phases offered"] = PF.offered + fa.offered;
  }
  struct DirB { u64 D[16]; u32 U[16][2]; }; map<pair<int, int>, DirB> dcache[2];
  const DirB& dirb(int i, int m, int b) { auto it = dcache[i].find({m, b}); if (it != dcache[i].end()) return it->second; DirB X; memset(&X, 0, sizeof X); const JInfo& J = Z[i].J(m); int N = Z[i].n + 1;
    auto orB = [&](const Bits& cz) { u8 r = 0; for (int w = 0; w < 3; w++) for (u64 t = cz[w]; t; t &= t - 1) r |= 1 | B[b].v[i][w * 64 + __builtin_ctzll(t)]; return r; };
    for (int s = 0; s < N; s++) { for (int t = 0; t < N; t++) { u8 q = orB(J.NPD[s][t]); for (int W = 0; W < 4; W++) if (q >> W & 1) X.D[s] |= 1ull << (W * N + t); }
      for (int u = 0; u < 2; u++) for (int q = 0; q < 2 * N; q++) if (orB(J.NPU[s][u][q]) >> 4 & 1) X.U[s][u] |= 1u << q; }
    return dcache[i][{m, b}] = X; }

  // ---- turning a phase back into text ----
  vector<Round> walk(const vector<Sig>& S, int i) { vector<Round> o; while (i >= 0) { o.push_back(Roff[S[i].round]); i = S[i].next; } return o; }
  PhaseSpec spec(const Phase& p) { PhaseSpec o; if (p.stem >= 0) { int q = p.stem; vector<Round> r; while (ST[q].next >= 0) { r.push_back(Roff[ST[q].round]); q = ST[q].next; } r.push_back(Rin[ST[q].round]); reverse(r.begin(), r.end()); o.stem = r; }
    auto first = [&](const vector<Sig>& S, const vector<Sig>& T, int i) { vector<Round> o; if (i < 0) return o; o.push_back(Rin[S[i].round]); auto r = walk(T, S[i].next); o.insert(o.end(), r.begin(), r.end()); return o; };
    if (p.type == 0) { o.kind = 0; o.b = walk(B, p.y); o.a = walk(A, p.z); }
    else if (p.type == 4) { o.kind = 0; o.a = first(AI, A, p.x); o.b = first(BI, B, p.y); }
    else { o.kind = 1; o.f = (p.type == 1 || p.type == 5) ? Foff[p.x] : Fin[p.x]; o.b = walk(B, p.y); o.a = walk(A, p.z); }
    return o; }

  struct State { u64 D[2]; u32 U[2]; int from, by; };
  vector<PhaseSpec> found; u64 states = 0, kept = 0;
  bool bfs() { Front f; vector<State> Q; bool hit = false;
    auto offer = [&](State s) { if (hit) return;
      if (mode != TERM && bothD(Z[0].n, s.D[0])) return;                                 // m already disagrees
      if ((track[1] & 16) && !s.U[1]) return;                                            // n cannot hang any more
      bool goal = (!(track[1] & 15) || bothD(Z[1].n, s.D[1])) && (!(track[0] & 16) || s.U[0] == 0);   // n has disagreed (if that is the fault) and everybody has decided at size m (if that is asked)
      Key k; for (int i = 0; i < 2; i++) { int N = Z[i].n + 1; if (track[i] & 15) k.put((i ? ~s.D[i] : s.D[i]) & (N == 16 ? ~0ull : (1ull << 4 * N) - 1), 4 * N); if (track[i] & 16) k.put((i ? ~s.U[i] : s.U[i]) & ((1ull << 2 * N) - 1), 2 * N); }
      if (!goal && !f.add(k.w, Q.size())) return;
      Q.push_back(s); if (goal) hit = true; };
    State s0; for (int i = 0; i < 2; i++) { s0.D[i] = track[i] & 15 ? startD(Z[i].n) : 0; s0.U[i] = track[i] & 16 ? startU(Z[i]) : 0; } s0.from = s0.by = -1; offer(s0);
    for (size_t q = 0; q < Q.size() && !hit; q++) { State s = Q[q]; states++; for (int e : PF.tag) { State t; for (int i = 0; i < 2; i++) { t.D[i] = imageD(Z[i].n, s.D[i], P[e].r[i].D); t.U[i] = imageU(Z[i].n, s.U[i], P[e].r[i].U); } t.from = q; t.by = e; offer(t); if (hit) break; } }
    kept = f.size();
    if (hit) { for (int q = Q.size() - 1; Q[q].from >= 0; q = Q[q].from) found.push_back(spec(P[Q[q].by])); reverse(found.begin(), found.end()); }
    return hit; }

  bool run() { rounds(); paths(false, A, fA); paths(true, B, fB); if (VERB > 1) fprintf(stderr, "  [%.1fs] rounds %zu/%zu forks %zu/%zu paths %zu %zu\n", now(), Rin.size(), Roff.size(), Fin.size(), Foff.size(), fA.size(), fB.size());
    inputPaths(false, A, fA, AI, fAI); inputPaths(true, B, fB, BI, fBI); stems();
    stat["rounds on inputs"] = Rin.size(); stat["rounds later"] = Roff.size(); stat["forks on inputs"] = Fin.size(); stat["forks later"] = Foff.size();
    stat["paths to the input"] = fA.size(); stat["paths to the decision"] = fB.size(); stat["paths input->input"] = fAI.size(); stat["paths input->decision"] = fBI.size(); stat["stems"] = fST.size();
    if (VERB > 1) fprintf(stderr, "  [%.1fs] input paths %zu %zu stems %zu\n", now(), fAI.size(), fBI.size(), fST.size());
    build(); if (VERB > 1) fprintf(stderr, "  [%.1fs] phases %zu\n", now(), PF.size());
    return bfs(); }
};

// every maximal set of guards that can be put in one order of strictness (rule R2)
static vector<vector<Guard>> chains(int d) { vector<Guard> G; for (int k = 0; k < d; k++) for (int p = 0; p < 4; p++) if (fits(d, true, {-1, 0}, {k, p})) G.push_back({k, p});
  vector<int> ok; int g = G.size(); for (int S = 0; S < 1 << g; S++) { bool c = true; for (int i = 0; i < g && c; i++) if (S >> i & 1) for (int j = 0; j < i; j++) if ((S >> j & 1) && !le(G[i], G[j]) && !le(G[j], G[i])) { c = false; break; } if (c) ok.push_back(S); }
  vector<vector<Guard>> o; set<int> in(ok.begin(), ok.end()); for (int S : ok) { bool top = true; for (int i = 0; i < g; i++) if (!(S >> i & 1) && in.count(S | 1 << i)) top = false; if (top) { vector<Guard> t; for (int i = 0; i < g; i++) if (S >> i & 1) t.push_back(G[i]); o.push_back(t); } }
  return o; }
static string names(const vector<Guard>& G) { static const char* P[] = {"any", "min", "most", "all"}; string s; for (auto g : G) s += (s.empty() ? "" : " ") + to_string(g.need) + P[g.pred]; return s; }

#ifndef SEARCH_NO_MAIN
int main(int c, char** v) { // search <mode> <d> <m> <n> [noprune] [v]
  if (c < 5) { fprintf(stderr, "search agree|cons|term|consd d m n [noprune] [simple] [v]     (n = 0: all sizes at once, see allsizes.hpp; simple = the construction in simple.hpp)\n"); return 2; }
  Mode mo = modeOf(v[1]); int d = atoi(v[2]), m = atoi(v[3]), n = atoi(v[4]);
  for (int i = 5; i < c; i++) { if (string(v[i]) == "noprune") PRUNE = false; if (string(v[i]) == "v") VERB = 2; if (string(v[i]) == "simple") SIMPLE = true; }
  int any = 0;
  for (auto& G : chains(d)) { double t = now(); Search S(d, m, n, mo, G); bool hit = S.run(); any |= hit;
    printf("%s d=%d m=%d n=%d guards {%s}: %s. phases %llu, states looked at %llu, %.1fs\n", v[1], d, m, n, names(G).c_str(), hit ? "BROKEN" : "nothing found, search complete", (unsigned long long)S.PF.size(), (unsigned long long)S.states, now() - t);
    if (VERB > 1 || !any) { printf("   "); for (auto& [k, x] : S.stat) printf(" %s: %llu;", k.c_str(), (unsigned long long)x); puts(""); }
    if (hit) { printf("  ALG %d %zu", d, S.found.size()); for (auto& p : S.found) printf(" %s", show(p).c_str()); puts(""); printf("  legal by core.hpp: %d\n", (int)legal(d, S.found)); }
    fflush(stdout); }
  return any;
}
#endif
