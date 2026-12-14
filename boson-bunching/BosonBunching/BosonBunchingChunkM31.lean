import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 31 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 31 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 31. -/
def colM31 : List E :=
  [(-90, 0), (-90, 0), (-54, 0), (-54, 0), (-36, 0), (-18, 9), (-27, -9), (-9, 9), (-18, -9), (-9, 0), (-27, -9), (-18, 9), (-18, -9), (-9, 9), (-9, 0)]

/-- Subtree value. -/
def valM31 : E := (-35581510091378339249424629760, 0)

theorem chunkM31 : gly restM colM31 = valM31 := by decide +kernel

end BosonBunching
