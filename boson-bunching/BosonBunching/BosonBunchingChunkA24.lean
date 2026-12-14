import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 24 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 24 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 24. -/
def colA24 : List E :=
  [(-5, 0), (-5, 0), (-3, 0), (-3, 0), (-2, 0), (-3, -2), (-2, -3), (-2, -1), (-1, -2), (-1, -1), (-1, 2), (1, 3), (-1, 1), (1, 2), (0, 1)]

/-- Subtree value. -/
def valA24 : E := (-1836598526753416151040, 0)

theorem chunkA24 : gly restA colA24 = valA24 := by decide +kernel

end BosonBunching
