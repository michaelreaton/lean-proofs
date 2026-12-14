import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 14 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 14 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 14. -/
def colA14 : List E :=
  [(-9, 0), (-11, 0), (-5, 0), (-7, 0), (-4, 0), (-3, -6), (-2, -9), (-2, -3), (-1, -6), (-1, -3), (3, 6), (7, 9), (1, 3), (5, 6), (2, 3)]

/-- Subtree value. -/
def valA14 : E := (-316460018565631180800, 0)

theorem chunkA14 : gly restA colA14 = valA14 := by decide +kernel

end BosonBunching
