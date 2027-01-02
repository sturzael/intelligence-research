# Independent checks

| File | What it does |
|---|---|
| `slow.cpp` | Plays through everything that `n` machines can do, for random legal algorithms. Written only from `Model.lean` and `Leaders.lean`. `runs.sh` starts the long runs, results in `out/slow.txt` |
| `literal.py` | The same, slower and closer to the text: every relation "p hears q" is tried. To compare with `slow read` |
| `planted.sh` | Algorithms whose answer is proved in Lean. The program must find the failures. Results in `out/planted.txt` |
| `kernels.sh` | Sends the proof and eight fakes (`Plant.lean`) through nanoda and through the kernel of Lean 4.37.1. Results in `out/kernels.txt` |

Build the first: `g++ -O2 -std=c++20 -o slow slow.cpp`.

What `kernels.sh` needs in `ext/` (not part of the proof, about 3 GB):
* `nanoda_lib`: https://github.com/ammkrn/nanoda_lib at 7aa17cf, with `"String.ofList"` in `src/util.rs` changed to `"String.mk"`, its name in Lean 4.24. `cargo build --release`.
* `lib/Export.olean`: `Export.lean` of https://github.com/leanprover/lean4export at b280a88, built with Lean 4.24 after two changes: `String.ofList` to `String.mk`, and `recursorNames.union names` to `names.foldl (·.insert ·) recursorNames`.
* `lean437`: the official release of Lean 4.37.1, unpacked. `lib437/Export/Compat.olean`, `Parse.olean`: from lean4export at cd26dd8, built with Lean 4.37.1.

`ExportAll.lean`, `Newest.lean` and the idea of `Plant.lean` come from experiment E027.
