import Watson

/-!
# Binary rank of powers of adjacency matrices: a first failure at any prescribed power: proofs

Each theorem of `Challenge` is proved here from the library `Watson`, which makes the same
definitions and develops the proofs.
-/

namespace Watson.Delay.Statement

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
      (∀ k ≥ m, binaryRank (power G.Adj k) < binaryRank G.Adj ^ k) :=
  _root_.Watson.Delay.graph_spectrum m hm

end Watson.Delay.Statement

namespace Watson.Delay.Pair.Statement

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
        2^t * binaryRank (power G.Adj k) ≤ binaryRank (power H.Adj k) :=
  _root_.Watson.Delay.Pair.matched_graphs m D N hm

end Watson.Delay.Pair.Statement
