import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 12 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 12 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 12. -/
def colC12 : List E :=
  [(10, 0), (10, 0), (6, 0), (6, 0), (4, 0), (2, -1), (3, 1), (1, -1), (2, 1), (1, 0), (-2, -3), (-3, -2), (-1, -2), (-2, -1), (-1, -1)]

/-- Subtree value. -/
def valC12 : E := (-2985051121887780462919680, -3705145041296277362442240)

theorem chunkC12 : gly restC colC12 = valC12 := by decide +kernel

end BosonBunching
