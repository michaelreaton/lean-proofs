import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 4 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 4 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 4. -/
def colM04 : List E :=
  [(58, 0), (62, 0), (34, 0), (38, 0), (24, 0), (14, -1), (21, 11), (7, -3), (14, 9), (7, 2), (15, 1), (10, -11), (10, 3), (5, -9), (5, -2)]

/-- Subtree value. -/
def valM04 : E := (8602387744165113588356874240, 0)

theorem chunkM04 : gly restM colM04 = valM04 := by decide +kernel

end BosonBunching
