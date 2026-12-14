import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 1 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 1 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 1. -/
def colA01 : List E :=
  [(35, 0), (35, 0), (21, 0), (21, 0), (14, 0), (21, 14), (14, 21), (14, 7), (7, 14), (7, 7), (7, -14), (-7, -21), (7, -7), (-7, -14), (0, -7)]

/-- Subtree value. -/
def valA01 : E := (128620671757031445626880, 0)

theorem chunkA01 : gly restA colA01 = valA01 := by decide +kernel

end BosonBunching
