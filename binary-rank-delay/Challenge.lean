import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Binary rank of powers of adjacency matrices: a first failure at any prescribed power

The binary rank of a 0/1 matrix is the least number of all-ones rectangles that partition its
ones (`Partition`, `HasBound`, `binaryRank`); a matrix is given by its support
`A : R → C → Prop`, and `power A k` is the `k`-fold Kronecker power, with rows and columns
indexed by `k`-tuples.  For a simple graph the matrix is its whole symmetric adjacency matrix
`G.Adj`, so a rectangle is an ordered pair of vertex sets and need not be paired with its
transpose.  Always `binaryRank (power A k) ≤ binaryRank A ^ k`.

`commonNeighbor A` says that every two rows have a common column with a one, `Supp A` is the
set of ones of `A`, and `close N A B` is the overlap condition.  For `N ≥ 1`, at most a `1/N`
fraction of the ones of `A` are not ones of `B`.  For `N = 0`, the overlap condition is vacuous.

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

end Watson

namespace Watson.Delay

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open Fintype
open scoped Classical
variable {X : Type} (A : X → X → Prop)

def commonNeighbor := ∀ x y, ∃ z, A x z ∧ A y z
def symmetric := ∀ x y, A x y ↔ A y x

end

end Watson.Delay

namespace Watson.Delay.Pair

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Fintype in
open scoped Classical in
abbrev Supp {X Y : Type} (A : X → Y → Prop) := {p : X × Y // A p.1 p.2}

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Fintype in
open scoped Classical in
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] in
def both (A B : X → X → Prop) (x y : X) := A x y ∧ B x y

open Fintype in
open scoped Classical in
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] in
def close (N : ℕ) (A B : X → X → Prop) :=
  N * card (Supp A) ≤ N * card (Supp (both A B)) + card (Supp A)

end Watson.Delay.Pair

namespace Watson.Delay.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Fintype in
open scoped Classical in
variable {U X : Type} {F : U → U → Prop} {A : X → X → Prop} in
/-- **A first failure at any prescribed power.**  For every `m ≥ 2` there is a finite
simple graph with distinct neighbourhoods, in which every two vertices have a common
neighbour, whose adjacency matrix has multiplicative binary rank at every power
`k < m` and strictly smaller binary rank than `binaryRank G.Adj ^ k` at every power
`k ≥ m`. -/
theorem graph_spectrum (m : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G : SimpleGraph X),
      Function.Injective G.Adj ∧ (∀ x y, ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ k < m, binaryRank (power G.Adj k) = binaryRank G.Adj ^ k) ∧
      (∀ k ≥ m, binaryRank (power G.Adj k) < binaryRank G.Adj ^ k) := by
  sorry

end Watson.Delay.Statement

namespace Watson.Delay.Pair.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Fintype in
open scoped Classical in
/-- **Matched graphs.**  For every `m ≥ 2`, `D` and `N` there are two simple graphs on the
same finite vertex set whose direct powers all have distinct neighbourhoods, a common
neighbour for every two vertices and the same number of edges, with (for `N ≥ 1`) at most
a `1/N` fraction of the edges of the first missing from the second, equal binary ranks, and
equal binary ranks of all powers below `m`.  The binary rank of the second is
multiplicative at every power; that of the first is below it by more than `D^k` at
every power `k ≥ m`, and, for some `b > 0`, by a factor `2^t` at every power
`k ≥ b t`. -/
theorem matched_graphs (m D N : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G H : SimpleGraph X),
      (∀ k, Function.Injective (power G.Adj k) ∧ Function.Injective (power H.Adj k) ∧
        commonNeighbor (power G.Adj k) ∧ commonNeighbor (power H.Adj k) ∧
        card (Supp (power G.Adj k)) = card (Supp (power H.Adj k))) ∧
      close N G.Adj H.Adj ∧ binaryRank G.Adj = binaryRank H.Adj ∧
      (∀ k, binaryRank (power H.Adj k) = binaryRank H.Adj ^ k) ∧
      (∀ k < m, binaryRank (power G.Adj k) = binaryRank (power H.Adj k)) ∧
      (∀ k ≥ m, binaryRank (power G.Adj k) + D^k < binaryRank (power H.Adj k)) ∧
      ∃ b > 0, ∀ t k : ℕ, b*t ≤ k →
        2^t * binaryRank (power G.Adj k) ≤ binaryRank (power H.Adj k) := by
  sorry

end Watson.Delay.Pair.Statement
