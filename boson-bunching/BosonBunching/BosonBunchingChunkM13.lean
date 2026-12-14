import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 13 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 13 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 13. -/
def colM13 : List E :=
  [(-10, 0), (-10, 0), (-6, 0), (-6, 0), (-4, 0), (-2, 1), (-3, -1), (-1, 1), (-2, -1), (-1, 0), (-3, -1), (-2, 1), (-2, -1), (-1, 1), (-1, 0)]

/-- Subtree value. -/
def valM13 : E := (-231390537401410578081054720, 0)

theorem chunkM13 : gly restM colM13 = valM13 := by decide +kernel

end BosonBunching
