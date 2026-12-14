import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 30 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 30 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 30. -/
def colM30 : List E :=
  [(-70, 0), (-70, 0), (-42, 0), (-42, 0), (-28, 0), (-14, 7), (-21, -7), (-7, 7), (-14, -7), (-7, 0), (-21, -7), (-14, 7), (-14, -7), (-7, 7), (-7, 0)]

/-- Subtree value. -/
def valM30 : E := (-14326160330685031170935685120, 0)

theorem chunkM30 : gly restM colM30 = valM30 := by decide +kernel

end BosonBunching
