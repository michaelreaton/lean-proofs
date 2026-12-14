import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 9 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 9 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 9. -/
def colA09 : List E :=
  [(11, 0), (9, 0), (7, 0), (5, 0), (4, 0), (9, 2), (6, 3), (6, 1), (3, 2), (3, 1), (7, -2), (3, -3), (5, -1), (1, -2), (2, -1)]

/-- Subtree value. -/
def valA09 : E := (8194706827611757608960, 0)

theorem chunkA09 : gly restA colA09 = valA09 := by decide +kernel

end BosonBunching
