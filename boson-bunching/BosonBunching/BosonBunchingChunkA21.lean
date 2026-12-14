import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 21 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 21 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 21. -/
def colA21 : List E :=
  [(-7, 0), (-3, 0), (-5, 0), (-1, 0), (-2, 0), (-9, 2), (-6, 3), (-6, 1), (-3, 2), (-3, 1), (-11, -2), (-9, -3), (-7, -1), (-5, -2), (-4, -1)]

/-- Subtree value. -/
def valA21 : E := (-11686932989830103040000, 0)

theorem chunkA21 : gly restA colA21 = valA21 := by decide +kernel

end BosonBunching
