// One kind of object, two levels. Everything is a RULE TABLE: w[condition][action], with a mask of which rules exist.
//   A SOLVER picks proof moves for real Lean theorems. Its conditions describe what has happened in this proof attempt.
//   A METHOD picks edits. Its conditions describe how the editing has gone so far. A method can edit a solver, and it can edit a method, itself included.
// The unit of work is one ATTEMPT: one solver trying one theorem with CALLS tactic calls. Every comparison is charged, accepted or not.
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define K 15                 // proof moves
#define NS 241               // proof states: start, after one move, after two
#define MC 52                // most conditions
#define MA 16                // most actions
#define CALLS 6
#define OPS 9                // kinds of edit
typedef struct { float w[MC][MA]; uint8_t on[MC][MA]; } Obj;   // the shape (nc, na) is known from the level
typedef struct { int nc, na; } Shape;
static const Shape SOLVER = {52, 16}, METHOD = {20, OPS};
typedef struct { const uint8_t *T; const int64_t *first; const int32_t *size, *half; } World;   // T[theorem][state][move]: 0 nothing, 1 moved on, 2 proved, 3 no use
typedef struct { int c, a, c2, a2; } Hint;                     // a (condition, action) from a success, and one from a failure. -1 if none

static inline uint64_t next(uint64_t *s) { uint64_t z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline uint64_t mix(uint64_t a, uint64_t b) { uint64_t s = a; s = next(&s) ^ b; return next(&s); }
static inline float uni(uint64_t *s) { return (float)(next(s) >> 40) * (1.0f / 16777216.0f); }
static inline int below(uint64_t *s, int n) { return (int)(uni(s) * n); }
static float normal(uint64_t *s) { float r = sqrtf(-2.0f * logf(1.0f - uni(s))); return r * cosf(6.2831853f * uni(s)); }

static int choose(const float *v, const uint8_t *ok, int n, float u) {   // softmax over the allowed actions
  float m = -1e9f, t = 0, e[MA]; for (int i = 0; i < n; i++) if (ok[i] && v[i] > m) m = v[i];
  for (int i = 0; i < n; i++) t += e[i] = ok[i] ? expf(v[i] - m) : 0;
  u *= t; int last = 0; for (int i = 0; i < n; i++) if (ok[i]) { last = i; u -= e[i]; if (u < 0) return i; }
  return last;
}

// ---- One attempt. Returns 1 if proved. Conditions: 0 always, 1-3 depth, 4 last call did nothing, 5 last call moved on, 6-20 last move, 21-35 move a did nothing at the start, 36-50 move a moved on at the start, 51 half the calls used.
#define ADD(c) { const float *r = x->w[c]; for (int i = 0; i < MA; i++) v[i] += r[i]; }
typedef struct { uint64_t set; int a; } Step;
static int attempt(const World *W, int thm, const Obj *x, uint64_t s, Step *log, int *steps) {
  const uint8_t *T = W->T + (int64_t)thm * NS * K; uint8_t ok[3][MA]; int st = 0, depth = 0, last = -1, lasto = 0, n = 0; uint64_t root = 0;
  memset(ok, 1, sizeof ok); ok[0][K] = 0;
  for (int call = 0; call < CALLS;) {
    uint64_t set = root | 1 | (2ULL << depth); if (last >= 0) set |= (lasto == 1 ? 32ULL : 16ULL) | (64ULL << last); if (2 * call >= CALLS) set |= 1ULL << 51;
    float v[MA] = {0}; for (uint64_t b = set; b; b &= b - 1) { int c = __builtin_ctzll(b); ADD(c) }
    int any = 0; for (int i = 0; i < MA; i++) any |= ok[depth][i]; if (!any) break;
    int a = choose(v, ok[depth], MA, uni(&s)); log[n].set = set; log[n++].a = a;
    if (a == K) { depth = 0; st = 0; last = -1; call++; continue; }              // start over: costs a call like any other
    int o = T[st * K + a]; call++; last = a; lasto = o;
    if (o == 2) { *steps = n; return 1; }
    if (o != 1) { ok[depth][a] = 0; if (!depth) root |= 1ULL << (21 + a); continue; }
    if (!depth) root |= 1ULL << (36 + a);
    if (depth == 2) { ok[2][a] = 0; continue; }                                   // a third move that only moves on leads nowhere
    st = depth ? 1 + K + (st - 1) * K + a : 1 + a; depth++; memset(ok[depth], 1, MA);
  }
  *steps = n; return 0;
}
static int pickbit(uint64_t set, uint64_t *s) { int k = below(s, __builtin_popcountll(set)); while (k--) set &= set - 1; return __builtin_ctzll(set); }
// n theorems of family f, practice half (part 0) or exam half (part 1). Rivals get the same seed, so the same theorems and luck.
static int trial(const World *W, int f, int part, int n, uint64_t seed, const Obj *x, Hint *h) {
  Step log[2 * CALLS + 2]; int won = 0, ns = 0, nf = 0; uint64_t hs = mix(seed, 77); if (h) h->c = h->c2 = -1;
  for (int i = 0; i < n; i++) {
    uint64_t s = mix(seed, i); int lo = part ? W->half[f] : 0, hi = part ? W->size[f] : W->half[f], steps, r = attempt(W, (int)W->first[f] + lo + below(&s, hi - lo), x, s, log, &steps); won += r;
    if (h && steps) { int *m = r ? &ns : &nf; if (below(&hs, ++*m) == 0) { Step *p = &log[below(&hs, steps)]; int c = pickbit(p->set, &hs); if (r) { h->c = c; h->a = p->a; } else { h->c2 = c; h->a2 = p->a; } } }
  }
  return won;
}

// ---- Edits. They know nothing about what the table is for.
static int count(const Obj *x, Shape q) { int n = 0; for (int c = 0; c < q.nc; c++) for (int a = 0; a < q.na; a++) n += x->on[c][a]; return n; }
static int find(const Obj *x, Shape q, int n, uint64_t *s, int *c, int *a) { if (!n) return 0; int k = below(s, n); for (*c = 0; *c < q.nc; ++*c) for (*a = 0; *a < q.na; ++*a) if (x->on[*c][*a] && k-- == 0) return 1; return 0; }
static void put(Obj *x, int c, int a, float w) { x->w[c][a] = w; x->on[c][a] = 1; }
static void edit(Obj *x, Shape q, int op, const Hint *h, uint64_t *s) {
  int c, a, n = count(x, q); if (n == 0 && op != 1 && op != 2) op = 0; if ((op == 1 && h->c < 0) || (op == 2 && h->c2 < 0)) op = 0;
  switch (op) {
    case 0: put(x, below(s, q.nc), below(s, q.na), 2 * normal(s)); break;                                  // a new rule, blind
    case 1: put(x, h->c, h->a, x->w[h->c][h->a] + 1.5f); break;                                            // do more of something that was part of a success
    case 2: put(x, h->c2, h->a2, x->w[h->c2][h->a2] - 1.5f); break;                                        // do less of something that was part of a failure
    case 3: find(x, q, n, s, &c, &a); x->w[c][a] += .5f * normal(s); break;                                // adjust one rule
    case 4: for (c = 0; c < q.nc; c++) for (a = 0; a < q.na; a++) if (x->on[c][a]) x->w[c][a] += .3f * normal(s); break;  // adjust all
    case 5: find(x, q, n, s, &c, &a); x->on[c][a] = 0; x->w[c][a] = 0; break;                              // forget one
    case 6: find(x, q, n, s, &c, &a); { float w = x->w[c][a]; put(x, below(s, q.nc), a, w); } break;       // same action, another condition
    case 7: find(x, q, n, s, &c, &a); { float w = x->w[c][a]; put(x, c, below(s, q.na), w); } break;       // same condition, another action
    case 8: find(x, q, n, s, &c, &a); x->w[c][a] *= -1; break;                                             // the opposite
  }
}

// ---- Growing. A method chooses each edit. Method conditions: 0 always, 1 last edit kept, 2 last edit dropped, 3-11 last kind of edit, 12 nothing kept for 5 edits, 13 for 15, 14 fewer than 6 rules, 15 more than 20, 16 first quarter, 17 last quarter, 18 parent got under a third, 19 over two thirds.
typedef struct { int edits, n; } Grow;            // edits per growth, attempts per trial
typedef struct { int sons, edits, n, final; } Judge;   // how a method is judged: `sons` untrained solvers, grown `edits` edits with trials of n, then `final` attempts each
typedef struct { int level; const World *W; const int32_t *fams; int nf; Judge j; const int32_t *names; } Task;   // level 1: improve solvers for fams[0]. level 2: improve methods, judged on families drawn from fams. names: at level 2, label i means edit names[i]
typedef struct { int got, of; Hint h; } Score;

static Score score(const Task *t, const Obj *x, int n, uint64_t seed, int hint, uint64_t *work);
static uint64_t feel(int last, int kept, int stale, int rules, int g, int edits, float got) {
  uint64_t c = 1; if (last >= 0) c |= (kept ? 2 : 4) | (8ULL << last);
  if (stale >= 5) c |= 1 << 12; if (stale >= 15) c |= 1 << 13; if (rules < 6) c |= 1 << 14; if (rules > 20) c |= 1 << 15;
  if (4 * g < edits) c |= 1 << 16; if (4 * g >= 3 * edits) c |= 1 << 17; if (got < .3334f) c |= 1 << 18; if (got > .6667f) c |= 1 << 19; return c;
}
static const uint8_t ALL[MA] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
// M edits x. Each child meets the same tasks and luck as its parent, and replaces it only if it does strictly better. coin: replaced by luck instead.
static void grow(const Task *t, const Obj *M, Obj *x, Grow g, uint64_t seed, int coin, Hint *out, uint64_t *work) {
  Shape q = t->level == 1 ? SOLVER : METHOD; int last = -1, kept = 0, stale = 0, ns = 0, nf = 0; uint64_t hs = mix(seed, 5); if (out) out->c = out->c2 = -1; float frac = .5f;
  for (int i = 0; i < g.edits; i++) {
    uint64_t s = mix(seed, 1000 + i), ts = mix(s, 9); Score p = score(t, x, g.n, ts, 1, work); frac = (float)p.got / p.of;
    uint64_t set = feel(last, kept, stale, count(x, q), i, g.edits, frac); float v[MA] = {0}; for (uint64_t b = set; b; b &= b - 1) { const float *r = M->w[__builtin_ctzll(b)]; for (int a = 0; a < OPS; a++) v[a] += r[a]; }
    int op = choose(v, ALL, OPS, uni(&s)); Obj y = *x; edit(&y, q, t->names ? t->names[op] : op, &p.h, &s); Score r = score(t, &y, g.n, ts, 0, work);
    int yes = coin ? (next(&s) >> 62) == 0 : r.got > p.got; if (yes) *x = y; last = op; kept = yes; stale = yes ? 0 : stale + 1;
    if (out) { int *m = yes ? &ns : &nf; if (below(&hs, ++*m) == 0) { int c = pickbit(set, &hs); if (yes) { out->c = c; out->a = op; } else { out->c2 = c; out->a2 = op; } } }
  }
}
static Score score(const Task *t, const Obj *x, int n, uint64_t seed, int hint, uint64_t *work) {
  Score r = {0, 0, {-1, 0, -1, 0}};
  if (t->level == 1) { r.got = trial(t->W, t->fams[0], 0, n, seed, x, hint ? &r.h : 0); r.of = n; *work += n; return r; }
  int ns = 0, nf = 0; uint64_t hs = mix(seed, 6);      // a method is as good as the untrained solvers that it grows. n is the number of solvers
  for (int i = 0; i < n; i++) {
    uint64_t s = mix(seed, i); int f = t->fams[below(&s, t->nf)]; Task u = {1, t->W, &f, 1, t->j, 0}; Obj o; memset(&o, 0, sizeof o); Hint h;
    grow(&u, x, &o, (Grow){t->j.edits, t->j.n}, mix(s, 1), 0, hint ? &h : 0, work); r.got += trial(t->W, f, 0, t->j.final, mix(s, 2), &o, 0); r.of += t->j.final; *work += t->j.final;
    if (hint) { if (h.c >= 0 && below(&hs, ++ns) == 0) { r.h.c = h.c; r.h.a = h.a; } if (h.c2 >= 0 && below(&hs, ++nf) == 0) { r.h.c2 = h.c2; r.h.a2 = h.a2; } }
  }
  return r;
}

// ---- Entry points. Each runs L separate jobs.
// Solvers x (changed in place) grow on family fam[l] with method M[l].
void grow_solvers(const uint8_t *T, const int64_t *first, const int32_t *size, const int32_t *half, int L, const int32_t *fam, const uint64_t *seed, int edits, int n, const Obj *M, Obj *x, uint64_t *work) {
  World W = {T, first, size, half};
#pragma omp parallel for schedule(dynamic, 8)
  for (int l = 0; l < L; l++) { Task t = {1, &W, &fam[l], 1, {0, 0, 0, 0}, 0}; grow(&t, &M[l], &x[l], (Grow){edits, n}, seed[l], 0, 0, &work[l]); }
}
// Methods y (changed in place) are edited by methods M. fams: nf families per job. judge: sons, edits, n, final. names: what each label means when a METHOD is edited, one row per job. When a solver is edited, label i always means edit i.
void grow_methods(const uint8_t *T, const int64_t *first, const int32_t *size, const int32_t *half, int L, int nf, const int32_t *fams, const uint64_t *seed, int edits, const int32_t *judge, int coin, const int32_t *names, const Obj *M, Obj *y, uint64_t *work) {
  World W = {T, first, size, half};
#pragma omp parallel for schedule(dynamic, 1)
  for (int l = 0; l < L; l++) { Task t = {2, &W, &fams[l * nf], nf, {judge[0], judge[1], judge[2], judge[3]}, &names[l * OPS]}; Obj m = M[l]; grow(&t, &m, &y[l], (Grow){edits, judge[0]}, seed[l], coin, 0, &work[l]); }
}
void exam(const uint8_t *T, const int64_t *first, const int32_t *size, const int32_t *half, int L, const int32_t *fam, int part, const uint64_t *seed, int n, const Obj *x, int32_t *won) {
  World W = {T, first, size, half};
#pragma omp parallel for schedule(dynamic, 8)
  for (int l = 0; l < L; l++) won[l] = trial(&W, fam[l], part, n, seed[l], &x[l], 0);
}
int obj_size(void) { return sizeof(Obj); }
