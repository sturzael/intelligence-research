// The same test as cover.cpp, but with EVERY explicit phase up to given lengths instead of random ones. coverall mode d m n stem long short
//   stem = most rounds in the stem; of the two paths one has at most `long` rounds and the other at most `short`.
#define SEARCH_NO_MAIN
#include "search.cpp"
int main(int c, char** v) { if (c < 8) return 2; Mode mo = modeOf(v[1]); int d = atoi(v[2]), m = atoi(v[3]), n = atoi(v[4]), ms = atoi(v[5]), lo = atoi(v[6]), sh = atoi(v[7]);
  for (auto& G : chains(d)) { Search S(d, m, n, mo, G); bool hit = S.run(); u64 in = 0, out = 0; double t0 = now();
    vector<Round> R[2]; vector<Fork> F[2]; for (int on = 0; on < 2; on++) for (int h = -1; h < d; h++) for (int s = 0; s < 2; s++) for (auto g : G) if (fits(d, on, {h, s}, g)) { R[on].push_back({{h, s}, g}); for (auto k : G) if (fits(d, on, {h, s}, k)) F[on].push_back({{h, s}, g, k}); }
    auto all = [&](bool on, int len) { vector<vector<Round>> o{{}}; size_t from = 0; for (int i = 0; i < len; i++) { size_t to = o.size(); for (size_t q = from; q < to; q++) for (auto& r : R[on && i == 0]) { auto p = o[q]; p.push_back(r); o.push_back(p); } from = to; } return o; };
    auto mask = [&](Rel* r) { for (int i = 0; i < 2; i++) { if (!(S.track[i] & 15)) for (auto& x : r[i].D) x = 0; if (!(S.track[i] & 16)) for (auto& x : r[i].U) x[0] = x[1] = 0; } };
    unordered_set<string> known;                                                                // behaviours already looked up
    auto test = [&](const PhaseSpec& p) { Rel r[2] = {phaseRel(S.Z[0], p), phaseRel(S.Z[1], p)}; mask(r); auto k = S.relKey(r); string key((const char*)k.data(), k.size() * 8); if (known.count(key)) { in++; return; }
      if (S.PF.covered(k)) { in++; known.insert(key); } else { if (!out++) printf("  not covered: %s\n", show(p).c_str()); } };
    for (auto& st : all(true, ms)) { bool on = st.empty(); auto L = all(on, lo); for (int kind = 0; kind < 2; kind++) { auto Lk = kind ? all(false, lo) : L; PhaseSpec p; p.stem = st; p.kind = kind;
        for (size_t f = 0; f < (kind ? F[on].size() : 1); f++) { if (kind) p.f = F[on][f]; for (auto& a : Lk) for (auto& b : Lk) if (min(a.size(), b.size()) <= (size_t)sh) { p.a = a; p.b = b; test(p); } } } }
    printf("%s d=%d m=%d n=%d {%s}: closed set of %zu phases (%s). every explicit phase with a stem of at most %d rounds and paths of at most %d and %d rounds: %llu found in the closed set, %llu not; %zu different behaviours; %.0fs\n",
      v[1], d, m, n, names(G).c_str(), S.PF.size(), hit ? "BROKEN" : "search complete", ms, lo, sh, (unsigned long long)in, (unsigned long long)out, known.size(), now() - t0); fflush(stdout); } }
