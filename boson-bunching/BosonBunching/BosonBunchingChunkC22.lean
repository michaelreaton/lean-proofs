import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 22 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 22 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 22. -/
def colC22 : List E :=
  [(-22, 0), (-18, 0), (-14, 0), (-10, 0), (-8, 0), (-2, 7), (-3, 3), (-1, 5), (-2, 1), (-1, 2), (2, 9), (3, 6), (1, 6), (2, 3), (1, 3)]

/-- Subtree value. -/
def valC22 : E := (4489342264156187409776640, 17230602373956872322416640)

theorem chunkC22 : gly restC colC22 = valC22 := by decide +kernel

end BosonBunching
