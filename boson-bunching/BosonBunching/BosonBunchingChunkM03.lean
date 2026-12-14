import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 3 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 3 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 3. -/
def colM03 : List E :=
  [(42, 0), (38, 0), (26, 0), (22, 0), (16, 0), (6, -9), (9, -1), (3, -7), (6, 1), (3, -2), (15, 9), (10, 1), (10, 7), (5, -1), (5, 2)]

/-- Subtree value. -/
def valM03 : E := (2660994036044676317298032640, 0)

theorem chunkM03 : gly restM colM03 = valM03 := by decide +kernel

end BosonBunching
