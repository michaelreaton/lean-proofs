import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 31 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 31 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 31. -/
def colA31 : List E :=
  [(-45, 0), (-45, 0), (-27, 0), (-27, 0), (-18, 0), (-27, -18), (-18, -27), (-18, -9), (-9, -18), (-9, -9), (-9, 18), (9, 27), (-9, 9), (9, 18), (0, 9)]

/-- Subtree value. -/
def valA31 : E := (-456804146963649512079360, 0)

theorem chunkA31 : gly restA colA31 = valA31 := by decide +kernel

end BosonBunching
