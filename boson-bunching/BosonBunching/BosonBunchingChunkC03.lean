import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 3 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 3 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 3. -/
def colC03 : List E :=
  [(42, 0), (38, 0), (26, 0), (22, 0), (16, 0), (6, -9), (9, -1), (3, -7), (6, 1), (3, -2), (-6, -15), (-9, -10), (-3, -10), (-6, -5), (-3, -5)]

/-- Subtree value. -/
def valC03 : E := (146858568546288361663365120, -69050331921673308623339520)

theorem chunkC03 : gly restC colC03 = valC03 := by decide +kernel

end BosonBunching
