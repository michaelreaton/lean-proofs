import BosonBunching.BosonBunchingEisenstein

/-!
Kernel-checked Glynn subtree 17 of 32 for the matrix `Me`: the last
10 rows of the Glynn recursion started from the column-sum vector reached after the
first 5 rows with sign pattern number 17 (order of `reach`). Generated
outside Lean; the value is checked by `decide +kernel`, nothing else
is trusted.
-/

namespace BosonBunching

/-- Column sums after the first 5 rows, sign pattern 17. -/
def colM17 : List E :=
  [(18, 0), (22, 0), (10, 0), (14, 0), (8, 0), (6, 3), (9, 7), (3, 1), (6, 5), (3, 2), (3, -3), (2, -7), (2, -1), (1, -5), (1, -2)]

/-- Subtree value. -/
def valM17 : E := (617348957384776200268677120, 0)

theorem chunkM17 : gly restM colM17 = valM17 := by decide +kernel

end BosonBunching
