import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 25 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 25 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 25. -/
def colC25 : List E :=
  [(-30, 0), (-30, 0), (-18, 0), (-18, 0), (-12, 0), (-6, 3), (-9, -3), (-3, 3), (-6, -3), (-3, 0), (6, 9), (9, 6), (3, 6), (6, 3), (3, 3)]

/-- Subtree value. -/
def valC25 : E := (-30668310747001067730370560, 24435342778426316763955200)

theorem chunkC25 : gly restC colC25 = valC25 := by decide +kernel

end BosonBunching
