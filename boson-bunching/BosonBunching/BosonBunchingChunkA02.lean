import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 2 of 32 for the matrix `Ae`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 2 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 2. -/
def colA02 : List E :=
  [(31, 0), (29, 0), (19, 0), (17, 0), (12, 0), (21, 10), (14, 15), (14, 5), (7, 10), (7, 5), (11, -10), (-1, -15), (9, -5), (-3, -10), (2, -5)]

/-- Subtree value. -/
def valA02 : E := (74763122277304062443520, 0)

theorem chunkA02 : gly restA colA02 = valA02 := by decide +kernel

end BosonBunching
