import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 27 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 27 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 27. -/
def colA27 : List E :=
  [(-29, 0), (-31, 0), (-17, 0), (-19, 0), (-12, 0), (-15, -14), (-10, -21), (-10, -7), (-5, -14), (-5, -7), (-1, 14), (11, 21), (-3, 7), (9, 14), (2, 7)]

/-- Subtree value. -/
def valA27 : E := (-53793957410958158069760, 0)

theorem chunkA27 : gly restA colA27 = valA27 := by decide +kernel

end BosonBunching
