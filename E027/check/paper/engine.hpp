// Count-based engine for core ConsL algorithms with yes/no inputs (own work, from the 2017 paper only).
// A phase becomes a relation on "how many machines hold input 1" (plus one watched machine, or the
// set of values decided so far). Cross-checked against paper_slow.py, which follows the paper literally.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
typedef uint32_t u32;

enum { ANY = 0, SMOR = 1, MIN = 2, ALL = 3 };
enum { INP = 0, DEC = 1 };                       // fields 2, 3, ... are ephemeral
struct Guard { int num, den, pred; };
struct Ins { Guard g; int upd; };
struct Round { int send; vector<Ins> ins; bool uf = false; vector<pair<int, int>> th; };
typedef vector<Round> Phase;                     // a phase together with its round labels

// values allowed by a guard when h0 zeros and h1 ones are heard among n machines, as a bit mask
inline int allowed(const Guard& g, int h0, int h1, int n) {
  if (!((h0 + h1) * g.den > g.num * n)) return 0;
  switch (g.pred) {
    case ANY: return (h0 > 0 ? 1 : 0) | (h1 > 0 ? 2 : 0);
    case ALL: return h1 == 0 ? 1 : h0 == 0 ? 2 : 0;
    case MIN: return h0 > 0 ? 1 : 2;
    default: return h0 >= h1 ? 1 : 2;            // smor: smallest most often received
  }
}

struct Engine {
  int n;
  explicit Engine(int n_) : n(n_) {}
  struct Out { int x, b, used, c1, c2; };
  map<array<int, 6>, vector<Out>> cache;
  int code(int a, int b) const { return a * (n + 1) + b; }

  // All joint results of n machines each picking a tile of T. kind: 0 none, 1 inp, 2 dec, 3 ephemeral.
  const vector<Out>& outcomes(bool term, int k1, int k2, int T, int x, int b) {
    bool inp = k1 == 1 || k2 == 1;
    array<int, 6> key{term, k1, k2, T, inp ? x : 0, inp && term ? b : 0};
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
    typedef array<int8_t, 7> S;                  // x', b', used, a0, a1, b0, b1
    vector<S> cur{S{0, 0, 0, 0, 0, 0, 0}};
    auto add = [&](int old, bool watched) {
      vector<S> nxt;
      for (const S& s : cur)
        for (int t = 0; t < 9; t++) {
          if (!(T >> t & 1)) continue;
          int c[2] = {t / 3, t % 3}, k[2] = {k1, k2};
          S r = s;
          bool ok = true;
          for (int i = 0; i < 2; i++) {
            if (k[i] == 1) {
              int v = c[i] == 2 ? old : c[i];
              r[0] += v;
              if (watched) r[1] = v;
            } else if (k[i] == 2 && c[i] != 2) {
              if (watched) ok = false;           // the watched machine must stay undecided
              if (!term) r[2] |= 1 << c[i];
            } else if (k[i] == 3 && c[i] != 2) r[3 + 2 * i + c[i]]++;
          }
          if (ok) nxt.push_back(r);
        }
      sort(nxt.begin(), nxt.end());
      nxt.erase(unique(nxt.begin(), nxt.end()), nxt.end());
      cur.swap(nxt);
    };
    int ones = inp ? x : 0, zeros = n - ones;
    if (term) {
      add(inp ? b : 0, true);
      if (inp && b) ones--; else zeros--;
    }
    for (int i = 0; i < ones; i++) add(1, false);
    for (int i = 0; i < zeros; i++) add(0, false);
    vector<Out> res;
    for (const S& s : cur) res.push_back({s[0], s[1], s[2], code(s[3], s[4]), code(s[5], s[6])});
    return cache[key] = res;
  }

  struct Plan {                                  // what matters in each round, after dropping dead ends
    struct Rd { int send, sendSlot; vector<int> ins, kind, slot; vector<int> keep; };
    vector<Rd> rd;
  };

  // Fields by latest update; only nodes leading to an update of inp or dec matter (thesis Lemma A.2).
  static Plan plan(const Phase& ph) {
    int R = ph.size();
    vector<int> src(R + 1);                      // round that wrote the field sent in round i
    auto lu = [&](int f, int i) {
      for (int j = i - 1; j >= 1; j--)
        for (auto& in : ph[j - 1].ins) if (in.upd == f) return j;
      return 0;
    };
    for (int i = 1; i <= R; i++) src[i] = lu(ph[i - 1].send, i);
    vector<vector<char>> rel(R + 1);
    vector<int> lastUse(1, 0);
    for (int i = 0; i <= R; i++) rel[i].assign(i ? ph[i - 1].ins.size() : 0, 0);
    vector<vector<int>> last(R + 1);             // last round in which node (i, k) is usefully sent
    for (int i = 0; i <= R; i++) last[i].assign(rel[i].size(), 0);
    for (int i = R; i >= 1; i--) {
      for (size_t k = 0; k < ph[i - 1].ins.size(); k++) {
        int f = ph[i - 1].ins[k].upd;
        if (f == INP || f == DEC) rel[i][k] = 1;
        else if (last[i][k]) rel[i][k] = 1;
      }
      bool any = false;
      for (char c : rel[i]) any |= c;
      if (any && src[i] > 0)
        for (size_t k = 0; k < ph[src[i] - 1].ins.size(); k++)
          if (ph[src[i] - 1].ins[k].upd == ph[i - 1].send) last[src[i]][k] = max(last[src[i]][k], i);
    }
    Plan p;
    vector<pair<int, int>> live;                 // nodes (i, k) whose counts are still needed
    for (int i = 1; i <= R; i++) {
      Plan::Rd r;
      r.send = ph[i - 1].send;
      r.sendSlot = -1;
      for (size_t k = 0; k < rel[i].size(); k++) if (rel[i][k]) r.ins.push_back(k);
      if (r.ins.empty()) { p.rd.push_back(r); continue; }
      if (r.ins.size() > 2) { fprintf(stderr, "more than two useful updates in a round\n"); exit(2); }
      if (r.send != INP) {
        for (size_t s = 0; s < live.size(); s++)
          if (live[s].first == src[i] && ph[src[i] - 1].ins[live[s].second].upd == r.send) r.sendSlot = s;
        if (r.sendSlot < 0) { fprintf(stderr, "field sent before it is written\n"); exit(2); }
      } else if (src[i] != 0) { fprintf(stderr, "new input used in its own phase\n"); exit(2); }
      vector<pair<int, int>> nl;
      for (size_t s = 0; s < live.size(); s++)
        if (last[live[s].first][live[s].second] > i) { nl.push_back(live[s]); r.keep.push_back(s); }
      for (int k : r.ins) {
        int f = ph[i - 1].ins[k].upd;
        if (f == INP) r.kind.push_back(1), r.slot.push_back(-1);
        else if (f == DEC) r.kind.push_back(2), r.slot.push_back(-1);
        else { r.kind.push_back(3); r.slot.push_back(nl.size()); nl.push_back({i, k}); }
      }
      if (nl.size() > 2) { fprintf(stderr, "more than two live fields\n"); exit(2); }
      live = nl;
      p.rd.push_back(r);
    }
    return p;
  }

  // the tile sets a round offers: one per heard-of set if uniform, else their union
  void tiles(const Round& r, const vector<int>& ins, int m0, int m1, vector<int>& res) const {
    res.clear();
    int mb = n - m0 - m1, all = 0;
    for (int h0 = 0; h0 <= m0; h0++)
      for (int h1 = 0; h1 <= m1; h1++)
        for (int hb = 0; hb <= mb; hb++) {
          bool ok = true;
          for (auto& c : r.th) ok = ok && (h0 + h1 + hb) * c.second > c.first * n;
          if (!ok) continue;
          int T = 0, v1 = allowed(r.ins[ins[0]].g, h0, h1, n);
          if (!v1) v1 = 4;
          if (ins.size() == 1) { for (int a = 0; a < 3; a++) if (v1 >> a & 1) T |= 1 << (3 * a + 2); }
          else {
            int v2 = allowed(r.ins[ins[1]].g, h0, h1, n);
            if (!v2) v2 = 4;
            for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
              if ((v1 >> a & 1) && (v2 >> b & 1)) T |= 1 << (3 * a + b);
          }
          if (r.uf) res.push_back(T); else all |= T;
        }
    if (!r.uf) res.push_back(all);
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
  }

  // End states of a phase from x ones (and watched input b, if term): bit 4x'+used, or bit 2x'+b'.
  u64 run(const Phase& ph, const Plan& p, bool term, int x0, int b0) {
    typedef array<int16_t, 5> St;                // x, b, used, code of slot 0, code of slot 1
    vector<St> cur{St{(int16_t)x0, (int16_t)b0, 0, 0, 0}};
    vector<int> Ts;
    for (size_t i = 0; i < ph.size(); i++) {
      const Plan::Rd& r = p.rd[i];
      if (r.ins.empty()) continue;
      vector<St> nxt;
      int k1 = r.kind[0], k2 = r.kind.size() > 1 ? r.kind[1] : 0;
      bool inp = k1 == 1 || k2 == 1;
      for (const St& s : cur) {
        int m0, m1;
        if (r.send == INP) m1 = s[0], m0 = n - s[0];
        else { int c = s[3 + r.sendSlot]; m0 = c / (n + 1); m1 = c % (n + 1); }
        tiles(ph[i], r.ins, m0, m1, Ts);
        for (int T : Ts)
          for (const Out& o : outcomes(term, k1, k2, T, s[0], s[1])) {
            St t{0, 0, 0, 0, 0};
            t[0] = inp ? o.x : s[0];
            t[1] = inp && term ? o.b : s[1];
            t[2] = s[2] | o.used;
            for (size_t q = 0; q < r.keep.size(); q++) t[3 + q] = s[3 + r.keep[q]];
            if (r.slot[0] >= 0) t[3 + r.slot[0]] = o.c1;
            if (r.slot.size() > 1 && r.slot[1] >= 0) t[3 + r.slot[1]] = o.c2;
            nxt.push_back(t);
          }
      }
      sort(nxt.begin(), nxt.end());
      nxt.erase(unique(nxt.begin(), nxt.end()), nxt.end());
      cur.swap(nxt);
    }
    u64 res = 0;
    for (const St& s : cur) res |= 1ull << (term ? 2 * s[0] + s[1] : 4 * s[0] + s[2]);
    return res;
  }

  struct Rel { vector<u64> agr, term; bool operator<(const Rel& o) const { return tie(agr, term) < tie(o.agr, o.term); }
               bool operator==(const Rel& o) const { return agr == o.agr && term == o.term; } };
  Rel relation(const Phase& ph) {
    Plan p = plan(ph);
    Rel r;
    for (int x = 0; x <= n; x++) r.agr.push_back(run(ph, p, false, x, 0));
    for (int x = 0; x <= n; x++)
      for (int b = 0; b < 2; b++) r.term.push_back((b ? x > 0 : x < n) ? run(ph, p, true, x, b) : 0);
    return r;
  }

  // agreement: sets of (x, decided values); bit 4x+D. Returns false as soon as D = {0,1} is possible.
  u64 stepA(u64 S, const Rel& r) const {
    u64 out = 0;
    for (int x = 0; x <= n; x++)
      for (int D = 0; D < 4; D++) if (S >> (4 * x + D) & 1)
        for (u64 m = r.agr[x]; m; m &= m - 1) {
          int e = __builtin_ctzll(m);
          out |= 1ull << ((e & ~3) | (e & 3) | D);
        }
    return out;
  }
  u64 stepT(u64 S, const Rel& r) const {
    u64 out = 0;
    for (; S; S &= S - 1) out |= r.term[__builtin_ctzll(S)];
    return out;
  }
  u64 startA() const { u64 s = 0; for (int x = 0; x <= n; x++) s |= 1ull << (4 * x); return s; }
  u64 startT() const { u64 s = 0; for (int x = 0; x <= n; x++) { if (x < n) s |= 1ull << (2 * x); if (x) s |= 1ull << (2 * x + 1); } return s; }
  u64 clash() const { u64 s = 0; for (int x = 0; x <= n; x++) s |= 1ull << (4 * x + 3); return s; }

  bool agreement(const vector<const Rel*>& pre, const vector<const Rel*>& cyc) const {
    u64 S = startA(), bad = clash();
    for (auto r : pre) { S = stepA(S, *r); if (S & bad) return false; }
    u64 seen = S;
    for (;;) {
      for (auto r : cyc) { S = stepA(S, *r); if (S & bad) return false; }
      if (!(S & ~seen)) return true;
      S |= seen; seen = S;
    }
  }
  bool termination(const vector<const Rel*>& pre, const vector<const Rel*>& cyc) const {
    u64 S = startT();
    for (auto r : pre) S = stepT(S, *r);
    set<u64> seen;
    while (S) {
      if (!seen.insert(S).second) return false;  // a non-empty set comes back: an endless run exists
      for (auto r : cyc) S = stepT(S, *r);
    }
    return true;
  }
};
