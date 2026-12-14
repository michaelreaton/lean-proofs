import BosonBunching.BosonBunchingControl

/-!
Kernel-checked Glynn subtree 1 of 32 for the matrix `MeC`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 1 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 1. -/
def colC01 : List E :=
  [(70, 0), (70, 0), (42, 0), (42, 0), (28, 0), (14, -7), (21, 7), (7, -7), (14, 7), (7, 0), (-14, -21), (-21, -14), (-7, -14), (-14, -7), (-7, -7)]

/-- Subtree value. -/
def valC01 : E := (2752747130033294175098634240, -212414722452598727009894400)

theorem chunkC01 : gly restC colC01 = valC01 := by decide +kernel

end BosonBunching
