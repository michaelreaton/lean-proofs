import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 10 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 10 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 10. -/
def colC10 : List E :=
  [(14, 0), (6, 0), (10, 0), (2, 0), (4, 0), (-2, -11), (-3, -9), (-1, -7), (-2, -5), (-1, -4), (2, -9), (3, -6), (1, -6), (2, -3), (1, -3)]

/-- Subtree value. -/
def valC10 : E := (-8422974401152922450657280, -7896037252043167645040640)

theorem chunkC10 : gly restC colC10 = valC10 := by decide +kernel

end BosonBunching
