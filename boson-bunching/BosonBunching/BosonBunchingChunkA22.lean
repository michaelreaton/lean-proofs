import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 22 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 22 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 22. -/
def colA22 : List E :=
  [(-11, 0), (-9, 0), (-7, 0), (-5, 0), (-4, 0), (-9, -2), (-6, -3), (-6, -1), (-3, -2), (-3, -1), (-7, 2), (-3, 3), (-5, 1), (-1, 2), (-2, 1)]

/-- Subtree value. -/
def valA22 : E := (-8194706827611757608960, 0)

theorem chunkA22 : gly restA colA22 = valA22 := by decide +kernel

end BosonBunching
