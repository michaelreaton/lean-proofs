import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 31 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 31 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 31. -/
def colC31 : List E :=
  [(-90, 0), (-90, 0), (-54, 0), (-54, 0), (-36, 0), (-18, 9), (-27, -9), (-9, 9), (-18, -9), (-9, 0), (18, 27), (27, 18), (9, 18), (18, 9), (9, 9)]

/-- Subtree value. -/
def valC31 : E := (-9720506711618454619139604480, 432943535007791036560834560)

theorem chunkC31 : gly restC colC31 = valC31 := by decide +kernel

end BosonBunching
