import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 4 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 4 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 4. -/
def colC04 : List E :=
  [(58, 0), (62, 0), (34, 0), (38, 0), (24, 0), (14, -1), (21, 11), (7, -3), (14, 9), (7, 2), (-14, -15), (-21, -10), (-7, -10), (-14, -5), (-7, -5)]

/-- Subtree value. -/
def valC04 : E := (1243856411308564929608417280, -85961245255897504316129280)

theorem chunkC04 : gly restC colC04 = valC04 := by decide +kernel

end BosonBunching
