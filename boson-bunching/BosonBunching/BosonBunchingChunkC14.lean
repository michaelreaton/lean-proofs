import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 14 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 14 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 14. -/
def colC14 : List E :=
  [(-18, 0), (-22, 0), (-10, 0), (-14, 0), (-8, 0), (-6, -3), (-9, -7), (-3, -1), (-6, -5), (-3, -2), (6, 3), (9, 2), (3, 2), (6, 1), (3, 1)]

/-- Subtree value. -/
def valC14 : E := (-757197536222613696675840, 1903104935022651003371520)

theorem chunkC14 : gly restC colC14 = valC14 := by decide +kernel

end BosonBunching
