import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 5 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 5 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 5. -/
def colM05 : List E :=
  [(38, 0), (42, 0), (22, 0), (26, 0), (16, 0), (10, 1), (15, 9), (5, -1), (10, 7), (5, 2), (9, -1), (6, -9), (6, 1), (3, -7), (3, -2)]

/-- Subtree value. -/
def valM05 : E := (2660994036044676317298032640, 0)

theorem chunkM05 : gly restM colM05 = valM05 := by decide +kernel

end BosonBunching
