import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 8 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 8 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 8. -/
def colC08 : List E :=
  [(42, 0), (38, 0), (26, 0), (22, 0), (16, 0), (6, -9), (9, -1), (3, -7), (6, 1), (3, -2), (-6, -15), (-9, -10), (-3, -10), (-6, -5), (-3, -5)]

/-- Subtree value. -/
def valC08 : E := (146858568546288361663365120, -69050331921673308623339520)

theorem chunkC08 : gly restC colC08 = valC08 := by decide +kernel

end BosonBunching
