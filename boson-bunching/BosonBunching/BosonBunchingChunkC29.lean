import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 29 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 29 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 29. -/
def colC29 : List E :=
  [(-62, 0), (-58, 0), (-38, 0), (-34, 0), (-24, 0), (-10, 11), (-15, -1), (-5, 9), (-10, -3), (-5, 2), (10, 21), (15, 14), (5, 14), (10, 7), (5, 7)]

/-- Subtree value. -/
def valC29 : E := (-1238609871508186128501964800, 184558399143640820487290880)

theorem chunkC29 : gly restC colC29 = valC29 := by decide +kernel

end BosonBunching
