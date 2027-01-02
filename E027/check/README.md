# How E027 was checked

Everything here is separate from the proof. If one of these had found a fault, the proof or its definitions would be in doubt. None did.

| Folder or file | What it does | Try it |
|---|---|---|
| [`slow.py`](slow.py) | Plays through every input, machine and lost message, written from the Lean definitions. [Examples](examples.txt), [2,000 random algorithms](random.txt) | `python3 slow.py` |
| [`search/`](search/) | Looks for a counterexample among all algorithms and all numbers of machines at once. Saved results in [`final/`](search/final/) and [`table.out`](search/table.out) | `cd search && mkdir -p bin && g++ -O3 -march=native -std=c++20 -o bin/everyn everyn.cpp && bin/everyn 3`. `./build.sh` builds all the programs in a few minutes |
| [`paper/`](paper/) | The language written down again from the 2017 paper, by an agent that had not seen our files | `cd paper && g++ -O2 -std=c++20 -o check check.cpp && python3 cross_naive2.py 11 2 1 3 25 400 2 2 2` |
| [`kernels/`](kernels/) | Sends the finished proof through Lean's kernel again (`Recheck.lean`) and through a newer Lean (`Newest.lean`). `Plant.lean` makes the fakes they must refuse. | See the top of each file |
| [`ExportAll.lean`](ExportAll.lean) | Writes the proof out for [nanoda](https://github.com/ammkrn/nanoda_lib), a checker that shares no code with Lean | Needs lean4export |
| [`language-2020/`](language-2020/) | The language of [a 2020 paper](https://arxiv.org/abs/2004.09621): where d + 1 follows from its theorem, and where one property alone needs more | `cd language-2020 && python3 chk_wide.py 2 4 < ex.txt` |
| [`naive.py`](naive.py) | An older slow checker that `search/` and `paper/` are compared with | |

AI agents wrote these programs as working tools. They run, but they are not tidy. The C++ needs gcc 13. In `language-2020/` leave out `-std=c++20`.
