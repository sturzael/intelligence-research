// Reads algorithms (one per line) and prints agreement and termination for n = 1..N.
// Line: N np { nr { send nins {num den pred upd} uf nth {num den} } } plen {idx} clen {idx}
#include "engine.hpp"
int main() {
  string line;
  map<int, unique_ptr<Engine>> eng;
  while (getline(cin, line)) {
    if (line.empty()) continue;
    istringstream in(line);
    int N, np;
    in >> N >> np;
    vector<Phase> ph(np);
    for (auto& p : ph) {
      int nr; in >> nr; p.resize(nr);
      for (auto& r : p) {
        int k, uf; in >> r.send >> k; r.ins.resize(k);
        for (auto& i : r.ins) in >> i.g.num >> i.g.den >> i.g.pred >> i.upd;
        in >> uf >> k; r.uf = uf; r.th.resize(k);
        for (auto& c : r.th) in >> c.first >> c.second;
      }
    }
    int pl, cl;
    in >> pl; vector<int> P(pl); for (int& v : P) in >> v;
    in >> cl; vector<int> C(cl); for (int& v : C) in >> v;
    if (!in || cl == 0) { cout << "bad line\n"; continue; }
    string out;
    for (int n = 1; n <= N; n++) {
      if (!eng[n]) eng[n] = make_unique<Engine>(n);
      Engine& e = *eng[n];
      vector<Engine::Rel> rel;
      for (auto& p : ph) rel.push_back(e.relation(p));
      vector<const Engine::Rel*> pre, cyc;
      for (int v : P) pre.push_back(&rel[v]);
      for (int v : C) cyc.push_back(&rel[v]);
      out += e.agreement(pre, cyc) ? 'A' : '-';
      out += e.termination(pre, cyc) ? 'T' : '-';
      out += n < N ? ' ' : '\n';
    }
    cout << out;
  }
}
