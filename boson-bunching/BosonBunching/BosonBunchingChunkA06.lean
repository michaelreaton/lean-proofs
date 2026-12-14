import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 6 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 6 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 6. -/
def colA06 : List E :=
  [(15, 0), (15, 0), (9, 0), (9, 0), (6, 0), (9, 6), (6, 9), (6, 3), (3, 6), (3, 3), (3, -6), (-3, -9), (3, -3), (-3, -6), (0, -3)]

/-- Subtree value. -/
def valA06 : E := (5770019951232700907520, 0)

theorem chunkA06 : gly restA colA06 = valA06 := by decide +kernel

end BosonBunching
