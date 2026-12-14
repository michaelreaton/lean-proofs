import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 10 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 10 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 10. -/
def colM10 : List E :=
  [(14, 0), (6, 0), (10, 0), (2, 0), (4, 0), (-2, -11), (-3, -9), (-1, -7), (-2, -5), (-1, -4), (9, 11), (6, 9), (6, 7), (3, 5), (3, 4)]

/-- Subtree value. -/
def valM10 : E := (232927046976364238120878080, 0)

theorem chunkM10 : gly restM colM10 = valM10 := by decide +kernel

end BosonBunching
