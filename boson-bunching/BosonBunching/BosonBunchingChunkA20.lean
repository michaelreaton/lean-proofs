import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 20 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 20 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 20. -/
def colA20 : List E :=
  [(3, 0), (7, 0), (1, 0), (5, 0), (2, 0), (-3, 6), (-2, 9), (-2, 3), (-1, 6), (-1, 3), (-9, -6), (-11, -9), (-5, -3), (-7, -6), (-4, -3)]

/-- Subtree value. -/
def valA20 : E := (-4782193030325804728320, 0)

theorem chunkA20 : gly restA colA20 = valA20 := by decide +kernel

end BosonBunching
