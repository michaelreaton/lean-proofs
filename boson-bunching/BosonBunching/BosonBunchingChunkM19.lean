import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 19 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 19 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 19. -/
def colM19 : List E :=
  [(-10, 0), (-10, 0), (-6, 0), (-6, 0), (-4, 0), (-2, 1), (-3, -1), (-1, 1), (-2, -1), (-1, 0), (-3, -1), (-2, 1), (-2, -1), (-1, 1), (-1, 0)]

/-- Subtree value. -/
def valM19 : E := (-231390537401410578081054720, 0)

theorem chunkM19 : gly restM colM19 = valM19 := by decide +kernel

end BosonBunching
