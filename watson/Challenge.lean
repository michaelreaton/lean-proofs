import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum

/-!
# A 609-rectangle partition for the fourth power of Watson's matrix: statements

T. Watson, *Nonnegative rank vs. binary rank*, arXiv:1603.07779.  The binary rank of a 0/1 matrix
is the least number of all-ones rectangles that partition its ones (`Partition`, `HasBound`,
`binaryRank`); a matrix is given by its support `A : R → C → Prop`.  `watson` is the 5 × 6 matrix
of the proof of his Theorem 2(2) (page 9 of the arXiv PDF): its columns are all the columns with a
1 in the bottom row and two 1's among the top four rows, in the order 12, 13, 14, 23, 24, 34.
`power A k` is the `k`-fold Kronecker power, with rows and columns indexed by `k`-tuples.
Conjecture 1 (page 10) is that `binaryRank (power watson k) = 5^k` for every `k`.  `Edges.inc` is
the incidence matrix of a loopless multigraph with an extra all-ones row `none`; `watson` is that of
the complete graph on four vertices.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace Watson

variable {R C V : Type} {k : ℕ} in
/-- A binary matrix is represented by its support. Each entry of the
support belongs to exactly one rectangle, and no zero belongs to any. -/
def Partition (A : R → C → Prop) (ι : Type)
    (rows : ι → R → Prop) (cols : ι → C → Prop) : Prop :=
  (∀ i r c, rows i r → cols i c → A r c) ∧
  (∀ r c, A r c → ∃! i, rows i r ∧ cols i c)

variable {R C V : Type} {k : ℕ} in
def HasBound (A : R → C → Prop) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (rows : ι → R → Prop) (cols : ι → C → Prop),
    Fintype.card ι ≤ n ∧ Partition A ι rows cols

variable {R C V : Type} {k : ℕ} in
noncomputable def binaryRank (A : R → C → Prop) : ℕ :=
  sInf {n | HasBound A n}

variable {R C V : Type} {k : ℕ} in
def power (A : R → C → Prop) (k : ℕ) (r : Fin k → R) (c : Fin k → C) : Prop :=
  ∀ i, A (r i) (c i)

variable {R C V : Type} {k : ℕ} in
structure Edges (V C : Type) where
  lo : C → V
  hi : C → V
  ne : ∀ c, lo c ≠ hi c

end Watson

namespace Watson.Edges

variable {R C V : Type} {k : ℕ} in
variable (G : Edges V C) in
def inc (r : Option V) (c : C) : Prop :=
  r = none ∨ r = some (G.lo c) ∨ r = some (G.hi c)

end Watson.Edges

namespace Watson

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def table : Fin 5 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false],
    ![true, false, false, true, true, false],
    ![false, true, false, true, false, true],
    ![false, false, true, false, true, true],
    ![true, true, true, true, true, true]]

def watson (i : Fin 5) (j : Fin 6) : Prop := table i j = true

end Watson

namespace Watson.Cube

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open Fintype
open scoped Classical

abbrev Face := Fin 3 × Fin 4
abbrev Column := Fin 3 → Fin 6

end

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open Fintype
open scoped Classical

abbrev Rows := Fin 3 → Fin 5
def stars (r : Rows) : ℕ := ∑ i, if r i = 4 then 1 else 0

end

end Watson.Cube

namespace Watson.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **The fourth power.**  The ones of the fourth Kronecker power of Watson's matrix are
partitioned by at most 609 all-ones rectangles. -/
theorem watson_partition : HasBound (power watson 4) 609 := by
  sorry

/-- The binary rank of the fourth Kronecker power of Watson's matrix is at most 609, which is
below `5^4 = 625`. -/
theorem watson_four : binaryRank (power watson 4) ≤ 609 := by
  sorry

/-- **Conjecture 1 fails at every power `k ≥ 4`.**  The binary rank of the `k`-th Kronecker
power of Watson's matrix is at most `609 * 5^(k - 4)`, hence below `5^k`. -/
theorem watson_drop (k : ℕ) (hk : 4 ≤ k) :
    binaryRank (power watson k) ≤ 609 * 5 ^ (k - 4) ∧
    binaryRank (power watson k) < 5 ^ k := by
  sorry

end Watson.Statement

namespace Watson.Edges.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Fintype in
open scoped Classical in
variable {V C : Type} {m : ℕ} (G : Edges V C) [DecidableEq V] in
/-- A bound for the augmented incidence matrix of *any* loopless
multigraph. At order equal to the (even) vertex count the one-wildcard
layer costs strictly less than the number of its rows. -/
theorem paired_bound [Fintype V] [Nonempty V] (m : ℕ) :
    HasBound (power G.inc (m+m))
      (((card V + 1)^(m+m) - (m+m) * card V ^ (m+m-1)) +
       (card V ^ (m+m) - card V ^ m)) := by
  sorry

end Watson.Edges.Statement

namespace Watson.Cube.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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
    ∃ q r s, R q r ∧ R q s ∧ stars r ≠ stars s := by
  sorry

end Watson.Cube.Statement
