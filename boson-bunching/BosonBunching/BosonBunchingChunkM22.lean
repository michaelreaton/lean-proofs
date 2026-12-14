import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 22 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 22 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 22. -/
def colM22 : List E :=
  [(-22, 0), (-18, 0), (-14, 0), (-10, 0), (-8, 0), (-2, 7), (-3, 3), (-1, 5), (-2, 1), (-1, 2), (-9, -7), (-6, -3), (-6, -5), (-3, -1), (-3, -2)]

/-- Subtree value. -/
def valM22 : E := (-617348957384776200268677120, 0)

theorem chunkM22 : gly restM colM22 = valM22 := by decide +kernel

end BosonBunching
