# E026: AI workers that hand down proof tools, with Lean as judge

**Not approved and not run.** This folder holds only the judge. It builds Lean proof tools from text, tries them on theorems and refuses cheats such as `sorry`, `native_decide` or using the theorem itself.

To fix before use: turn off `Elab.async`, check helper lemmas for hidden `sorry`, and allow the support lemmas that `grind` and `omega` rely on.
