import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 25 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 25 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 25. -/
def colA25 : List E :=
  [(-15, 0), (-15, 0), (-9, 0), (-9, 0), (-6, 0), (-9, -6), (-6, -9), (-6, -3), (-3, -6), (-3, -3), (-3, 6), (3, 9), (-3, 3), (3, 6), (0, 3)]

/-- Subtree value. -/
def valA25 : E := (-5770019951232700907520, 0)

theorem chunkA25 : gly restA colA25 = valA25 := by decide +kernel

end BosonBunching
