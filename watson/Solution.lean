import Watson

/-!
# A 609-rectangle partition for the fourth power of Watson's matrix: proofs

Each theorem of `Challenge` is proved here from the library `Watson`, which makes the same
definitions and develops the proofs.
-/

namespace Watson.Statement

/-- **The fourth power.**  The ones of the fourth Kronecker power of Watson's matrix are
partitioned by at most 609 all-ones rectangles. -/
theorem watson_partition : HasBound (power watson 4) 609 :=
  _root_.Watson.watson_partition

/-- The binary rank of the fourth Kronecker power of Watson's matrix is at most 609, which is
below `5^4 = 625`. -/
theorem watson_four : binaryRank (power watson 4) ≤ 609 :=
  _root_.Watson.watson_four

/-- **Conjecture 1 fails at every power `k ≥ 4`.**  The binary rank of the `k`-th Kronecker
power of Watson's matrix is at most `609 * 5^(k - 4)`, hence below `5^k`. -/
theorem watson_drop (k : ℕ) (hk : 4 ≤ k) :
    binaryRank (power watson k) ≤ 609 * 5 ^ (k - 4) ∧
    binaryRank (power watson k) < 5 ^ k :=
  _root_.Watson.watson_drop k hk

end Watson.Statement

namespace Watson.Edges.Statement

open Fintype in
open scoped Classical in
variable {V C : Type} {m : ℕ} (G : Edges V C) [DecidableEq V] in
/-- A bound for the augmented incidence matrix of *any* loopless
multigraph. At order equal to the (even) vertex count the one-wildcard
layer costs strictly less than the number of its rows. -/
theorem paired_bound [Fintype V] [Nonempty V] (m : ℕ) :
    HasBound (power G.inc (m+m))
      (((card V + 1)^(m+m) - (m+m) * card V ^ (m+m-1)) +
       (card V ^ (m+m) - card V ^ m)) :=
  _root_.Watson.Edges.paired_bound G m

end Watson.Edges.Statement

namespace Watson.Cube.Statement

open Fintype in
open scoped Classical in
variable {Q : Type} [Fintype Q] (R : Q → Rows → Prop) (C : Q → Column → Prop) in
/-- **A necessary condition for a saving at the cube.**  A cover of the ones of the third
Kronecker power of Watson's matrix by fewer than 125 all-ones rectangles, overlaps
allowed, has a rectangle containing two rows with different numbers of copies of the
all-ones row (`stars`). -/
theorem must_mix
    (ho : ∀ q r e, R q r → C q e → power watson 3 r e)
    (hu : ∀ r e, power watson 3 r e → ∃ q, R q r ∧ C q e)
    (small : card Q < 125) :
    ∃ q r s, R q r ∧ R q s ∧ stars r ≠ stars s :=
  _root_.Watson.Cube.must_mix R C ho hu small

end Watson.Cube.Statement
