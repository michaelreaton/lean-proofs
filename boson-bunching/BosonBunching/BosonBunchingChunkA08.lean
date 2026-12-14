import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 8 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 8 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 8. -/
def colA08 : List E :=
  [(21, 0), (19, 0), (13, 0), (11, 0), (8, 0), (15, 6), (10, 9), (10, 3), (5, 6), (5, 3), (9, -6), (1, -9), (7, -3), (-1, -6), (2, -3)]

/-- Subtree value. -/
def valA08 : E := (19774117574721617264640, 0)

theorem chunkA08 : gly restA colA08 = valA08 := by decide +kernel

end BosonBunching
