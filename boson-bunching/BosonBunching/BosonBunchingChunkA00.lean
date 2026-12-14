import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 0 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 0 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 0. -/
def colA00 : List E :=
  [(45, 0), (45, 0), (27, 0), (27, 0), (18, 0), (27, 18), (18, 27), (18, 9), (9, 18), (9, 9), (9, -18), (-9, -27), (9, -9), (-9, -18), (0, -9)]

/-- Subtree value. -/
def valA00 : E := (456804146963649512079360, 0)

theorem chunkA00 : gly restA colA00 = valA00 := by decide +kernel

end BosonBunching
