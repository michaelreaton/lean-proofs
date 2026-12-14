import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 21 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 21 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 21. -/
def colC21 : List E :=
  [(-14, 0), (-6, 0), (-10, 0), (-2, 0), (-4, 0), (2, 11), (3, 9), (1, 7), (2, 5), (1, 4), (-2, 9), (-3, 6), (-1, 6), (-2, 3), (-1, 3)]

/-- Subtree value. -/
def valC21 : E := (8422974401152922450657280, 7896037252043167645040640)

theorem chunkC21 : gly restC colC21 = valC21 := by decide +kernel

end BosonBunching
