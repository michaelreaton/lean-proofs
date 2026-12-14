import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 2 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 2 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 2. -/
def colM02 : List E :=
  [(62, 0), (58, 0), (38, 0), (34, 0), (24, 0), (10, -11), (15, 1), (5, -9), (10, 3), (5, -2), (21, 11), (14, -1), (14, 9), (7, -3), (7, 2)]

/-- Subtree value. -/
def valM02 : E := (8602387744165113588356874240, 0)

theorem chunkM02 : gly restM colM02 = valM02 := by decide +kernel

end BosonBunching
