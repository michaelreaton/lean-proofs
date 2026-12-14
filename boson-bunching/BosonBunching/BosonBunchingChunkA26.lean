import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 26 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 26 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 26. -/
def colA26 : List E :=
  [(-19, 0), (-21, 0), (-11, 0), (-13, 0), (-8, 0), (-9, -10), (-6, -15), (-6, -5), (-3, -10), (-3, -5), (1, 10), (9, 15), (-1, 5), (7, 10), (2, 5)]

/-- Subtree value. -/
def valA26 : E := (-6986776494188074106880, 0)

theorem chunkA26 : gly restA colA26 = valA26 := by decide +kernel

end BosonBunching
