import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 18 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 18 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 18. -/
def colA18 : List E :=
  [(5, 0), (5, 0), (3, 0), (3, 0), (2, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 1), (1, -2), (-1, -3), (1, -1), (-1, -2), (0, -1)]

/-- Subtree value. -/
def valA18 : E := (1836598526753416151040, 0)

theorem chunkA18 : gly restA colA18 = valA18 := by decide +kernel

end BosonBunching
