import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 20 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 20 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 20. -/
def colM20 : List E :=
  [(6, 0), (14, 0), (2, 0), (10, 0), (4, 0), (6, 9), (9, 11), (3, 5), (6, 7), (3, 4), (-3, -9), (-2, -11), (-2, -5), (-1, -7), (-1, -4)]

/-- Subtree value. -/
def valM20 : E := (232927046976364238120878080, 0)

theorem chunkM20 : gly restM colM20 = valM20 := by decide +kernel

end BosonBunching
