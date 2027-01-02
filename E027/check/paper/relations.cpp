// prints the relation of each phase (one per line, same format as check.cpp) at two machine counts, as closure's DUMP does
#include "engine.hpp"
int main(int argc, char** argv) {
  if (argc < 3) return 1;
  Engine a(atoi(argv[1])), b(atoi(argv[2]));
  string line;
  while (getline(cin, line)) {
    istringstream in(line); int nr; in >> nr; Phase p(nr);
    for (auto& r : p) { int k, uf; in >> r.send >> k; r.ins.resize(k);
      for (auto& i : r.ins) in >> i.g.num >> i.g.den >> i.g.pred >> i.upd;
      in >> uf >> k; r.uf = uf; r.th.resize(k); for (auto& c : r.th) in >> c.first >> c.second; }
    for (Engine* e : {&a, &b}) { auto r = e->relation(p); for (u64 v : r.agr) printf("%llx,", (unsigned long long)v); for (u64 v : r.term) printf("%llx,", (unsigned long long)v); }
    puts("");
  }
}
