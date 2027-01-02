// The improvement loop, compiled.
// A SOLVER is 45 likings: how much it likes each of 15 proof moves at each of 3 steps.
// An IMPROVER is 46 numbers: how boldly it changes a solver, then how much more or less boldly for each liking.
// Z[theorem][script] is 1 if that three-move script proves that theorem. Lean filled it in.
#include <math.h>
#include <stdint.h>
#include <string.h>
#define K 15
#define D (3 * K)
#define E (1 + D)
#define ROW (K + 1)
#define ODDS (3 * ROW)
#define MIN(a, b) ((a) < (b) ? (a) : (b))
#define MAX(a, b) ((a) > (b) ? (a) : (b))
#define MAXN 64
#define MAXT 8
#define MAXP 64

static inline uint64_t next(uint64_t *s) { uint64_t z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline uint64_t mix(uint64_t a, uint64_t b) { uint64_t s = a; s = next(&s) ^ b; return next(&s); }
static inline float uni(uint64_t *s) { return (float)(next(s) >> 40) * (1.0f / 16777216.0f); }
static void normals(uint64_t *s, float *z, int n) {
  for (int i = 0; i < n; i += 2) { float r = sqrtf(-2.0f * logf(1.0f - uni(s))), a = 6.2831853f * uni(s); z[i] = r * cosf(a); if (i + 1 < n) z[i + 1] = r * sinf(a); }
}

typedef struct { const uint8_t *Z; const int64_t *first; const int32_t *half; int n, tries; } World;
typedef struct { int thm[MAXN]; float u[MAXN * MAXT * 3]; } Luck;  // which theorems come up, and the luck of every try. Rivals share it.

static void odds(const float *x, float *c) {  // likings to running totals of the chance of each move. Each row has a spare last place.
  for (int j = 0; j < 3; j++, x += K, c += ROW) {
    float m = x[0], t = 0;
    for (int i = 1; i < K; i++) if (x[i] > m) m = x[i];
    for (int i = 0; i < K; i++) c[i] = t += expf(x[i] - m);
    for (int i = 0; i < K; i++) c[i] /= t;
    c[K - 1] = c[K] = 2;
  }
}
static void draw(const World *w, int f, uint64_t s, Luck *l) {
  for (int i = 0; i < w->n; i++) l->thm[i] = (int)(uni(&s) * w->half[f]);
  for (int i = 0; i < w->n * w->tries * 3; i++) l->u[i] = uni(&s);
}
static inline int pick(const float *c, float u) { int a = 0; for (int i = 0; i < ROW; i++) a += u >= c[i]; return a; }  // the first move whose running total passes u
static int solves(const World *w, int f, const float *c, const Luck *l) {  // how many of the n theorems get proved within the allowed tries
  int won = 0;
  for (int i = 0; i < w->n; i++) {
    const uint8_t *z = w->Z + (w->first[f] + l->thm[i]) * K * K * K; const float *u = l->u + i * w->tries * 3;
    for (int t = 0; t < w->tries; t++, u += 3) if (z[(pick(c, u[0]) * K + pick(c + ROW, u[1])) * K + pick(c + 2 * ROW, u[2])]) { won++; break; }
  }
  return won;
}

static void change_solver(const float *x, const float *h, uint64_t *s, float *y) { float z[D + 1]; normals(s, z, D); for (int i = 0; i < D; i++) y[i] = x[i] + expf(h[0] + h[1 + i]) * z[i]; }

typedef struct { float one, each; } Step;  // how far overall boldness and each liking's own boldness move when an improver is changed
static void change_improver(const float *h, uint64_t *s, Step e, float *k) {
  float z[E], m = 0; normals(s, z, E); k[0] = MIN(MAX(h[0] + e.one * z[0], -5.0f), 3.0f);  // boldness stays between 0.0067 and 20
  if (e.each <= 0) { memcpy(k + 1, h + 1, D * sizeof *k); return; }
  for (int i = 1; i < E; i++) { k[i] = MIN(MAX(h[i] + e.each * z[i], -4.0f), 4.0f); m += k[i]; }
  for (int i = 1; i < E; i++) k[i] -= m / D;  // overall boldness is the first number's job
}
void change_improvers(int L, float one, float each, const uint64_t *seed, const float *h, float *k) {
  for (int l = 0; l < L; l++) { uint64_t s = seed[l]; change_improver(h + l * E, &s, (Step){one, each}, k + l * E); }
}

// One line. Each generation makes one changed copy and keeps it if it proves more of the same n theorems.
// own = 1: the copy also gets a changed improver, which made it and is kept or lost with it.
static void line(const World *w, int f, uint64_t seed, int from, int to, int own, Step e, float *X, float *H) {
  float y[D], k[E], c[ODDS], d[ODDS]; Luck luck; odds(X, c);
  for (int g = from; g < to; g++) {
    uint64_t s = mix(seed, g); draw(w, f, mix(s, 1), &luck);
    if (own) change_improver(H, &s, e, k); else memcpy(k, H, sizeof k);
    change_solver(X, k, &s, y); odds(y, d);
    if (solves(w, f, d, &luck) > solves(w, f, c, &luck)) { memcpy(X, y, sizeof y); memcpy(H, k, sizeof k); memcpy(c, d, sizeof d); }
  }
}

// As `own`, but P versions stay alive. Every version makes a changed copy, and the best P of the 2P carry on. A parent beats a copy that did equally well. Other ties go by luck.
static void crowd(const World *w, int f, uint64_t seed, int P, int from, int to, Step e, float *X, float *H) {
  static _Thread_local float y[2 * MAXP][D], k[2 * MAXP][E]; float c[ODDS]; Luck luck;
  for (int g = from; g < to; g++) {
    uint64_t s = mix(seed, g); float key[2 * MAXP]; int order[2 * MAXP]; draw(w, f, mix(s, 1), &luck);
    for (int p = 0; p < P; p++) { memcpy(y[p], X + p * D, sizeof y[0]); memcpy(k[p], H + p * E, sizeof k[0]); change_improver(k[p], &s, e, k[P + p]); change_solver(y[p], k[P + p], &s, y[P + p]); }
    for (int p = 0; p < 2 * P; p++) { odds(y[p], c); key[p] = solves(w, f, c, &luck) + .5f * uni(&s) + (p < P ? .5f : 0); }
    for (int p = 0; p < 2 * P; p++) { int j = p; while (j && key[order[j - 1]] < key[p]) { order[j] = order[j - 1]; j--; } order[j] = p; }
    for (int p = 0; p < P; p++) { memcpy(X + p * D, y[order[p]], sizeof y[0]); memcpy(H + p * E, k[order[p]], sizeof k[0]); }
  }
}

// L separate lines, improver fixed.
void grow(const uint8_t *Z, const int64_t *first, const int32_t *half, int n, int tries, int L, int from, int to, const int32_t *fam, const uint64_t *seed, float *x, float *h) {
  World w = {Z, first, half, n, tries};
#pragma omp parallel for schedule(dynamic, 16)
  for (int l = 0; l < L; l++) line(&w, fam[l], seed[l], from, to, 0, (Step){0, 0}, x + l * D, h + l * E);
}

// Many lives in a row, the improver changing as it goes. Each life starts an untrained solver on a family from the line's own list. Only the improver carries over.
// P = 1: one line per life. P > 1: P versions kept alive.
void lives(const uint8_t *Z, const int64_t *first, const int32_t *half, int n, int tries, int L, int P, int count, int length, float one, float each, int lists, const int32_t *list, const uint64_t *seed, float *h) {
  World w = {Z, first, half, n, tries}; Step e = {one, each};
#pragma omp parallel for schedule(dynamic, 1)
  for (int l = 0; l < L; l++) for (int r = 0; r < count; r++) {
    static _Thread_local float x[MAXP * D]; float *H = h + (int64_t)l * P * E; uint64_t s = mix(seed[l], r); int f = list[l * lists + (int)(uni(&s) * lists)]; uint64_t sd = next(&s);
    memset(x, 0, sizeof x);
    if (P == 1) line(&w, f, sd, 0, length, 1, e, x, H); else crowd(&w, f, sd, P, 0, length, e, x, H);
  }
}

// How many of the theorems each solver proves over `tests` fresh draws. Same seed, same theorems and luck.
void test(const uint8_t *Z, const int64_t *first, const int32_t *half, int n, int tries, int L, int tests, const int32_t *fam, const uint64_t *seed, const float *x, int32_t *won) {
  World w = {Z, first, half, n, tries};
#pragma omp parallel for schedule(dynamic, 16)
  for (int l = 0; l < L; l++) {
    float c[ODDS]; Luck luck; odds(x + l * D, c); won[l] = 0;
    for (int t = 0; t < tests; t++) { draw(&w, fam[l], mix(seed[l] ^ 0x5bd1e995, t), &luck); won[l] += solves(&w, fam[l], c, &luck); }
  }
}
