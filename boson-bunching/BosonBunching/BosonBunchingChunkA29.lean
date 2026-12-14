import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 29 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 29 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 29. -/
def colA29 : List E :=
  [(-31, 0), (-29, 0), (-19, 0), (-17, 0), (-12, 0), (-21, -10), (-14, -15), (-14, -5), (-7, -10), (-7, -5), (-11, 10), (1, 15), (-9, 5), (3, 10), (-2, 5)]

/-- Subtree value. -/
def valA29 : E := (-74763122277304062443520, 0)

theorem chunkA29 : gly restA colA29 = valA29 := by decide +kernel

end BosonBunching
