import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 15 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 15 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 15. -/
def colC15 : List E :=
  [(-38, 0), (-42, 0), (-22, 0), (-26, 0), (-16, 0), (-10, -1), (-15, -9), (-5, 1), (-10, -7), (-5, -2), (10, 9), (15, 6), (5, 6), (10, 3), (5, 3)]

/-- Subtree value. -/
def valC15 : E := (-152105108346667162769817600, 22496713314435676734750720)

theorem chunkC15 : gly restC colC15 = valC15 := by decide +kernel

end BosonBunching
