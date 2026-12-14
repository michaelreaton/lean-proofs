import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 20 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 20 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 20. -/
def colC20 : List E :=
  [(6, 0), (14, 0), (2, 0), (10, 0), (4, 0), (6, 9), (9, 11), (3, 5), (6, 7), (3, 4), (-6, 3), (-9, 2), (-3, 2), (-6, 1), (-3, 1)]

/-- Subtree value. -/
def valC20 : E := (2070105199604679762247680, 5179400536399269844746240)

theorem chunkC20 : gly restC colC20 = valC20 := by decide +kernel

end BosonBunching
