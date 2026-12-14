import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 6 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 6 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 6. -/
def colM06 : List E :=
  [(30, 0), (30, 0), (18, 0), (18, 0), (12, 0), (6, -3), (9, 3), (3, -3), (6, 3), (3, 0), (9, 3), (6, -3), (6, 3), (3, -3), (3, 0)]

/-- Subtree value. -/
def valM06 : E := (1340484413253456341571010560, 0)

theorem chunkM06 : gly restM colM06 = valM06 := by decide +kernel

end BosonBunching
