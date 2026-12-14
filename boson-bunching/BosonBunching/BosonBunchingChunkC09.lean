import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 9 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 9 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 9. -/
def colC09 : List E :=
  [(22, 0), (18, 0), (14, 0), (10, 0), (8, 0), (2, -7), (3, -3), (1, -5), (2, -1), (1, -2), (-2, -9), (-3, -6), (-1, -6), (-2, -3), (-1, -3)]

/-- Subtree value. -/
def valC09 : E := (-4489342264156187409776640, -17230602373956872322416640)

theorem chunkC09 : gly restC colC09 = valC09 := by decide +kernel

end BosonBunching
