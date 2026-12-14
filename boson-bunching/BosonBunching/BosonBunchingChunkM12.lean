import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 12 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 12 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 12. -/
def colM12 : List E :=
  [(10, 0), (10, 0), (6, 0), (6, 0), (4, 0), (2, -1), (3, 1), (1, -1), (2, 1), (1, 0), (3, 1), (2, -1), (2, 1), (1, -1), (1, 0)]

/-- Subtree value. -/
def valM12 : E := (231390537401410578081054720, 0)

theorem chunkM12 : gly restM colM12 = valM12 := by decide +kernel

end BosonBunching
