import Pentagulation

/-!
# Minimum 3-connected pentagulations of an n-gon: proofs

Each theorem of `Challenge` is proved here from the library `Pentagulation`, which makes the same
definitions and develops the proofs.
-/

namespace Pentagulation.Hand.Statement

/-- **Exact value.** For `n ≥ 13`, the least number of pentagons in a
pentagulation of the `n`-gon is `n + 14`. -/
theorem isLeast_add_fourteen (n : ℕ) (hn : 13 ≤ n) : IsLeast {p | Admits n p} (n + 14) :=
  _root_.Pentagulation.Hand.isLeast_add_fourteen n hn

/-- **Lower bound.** For `n ≥ 13`, a pentagulation of the `n`-gon has at least
`n + 14` pentagons. -/
theorem add_fourteen_le (n p : ℕ) (hn : 13 ≤ n) (h : Admits n p) : n + 14 ≤ p :=
  _root_.Pentagulation.Hand.add_fourteen_le n p hn h

end Pentagulation.Hand.Statement

namespace Pentagulation.Statement

/-- **Upper bound.**  For `n ≥ 13` some 3-connected pentagulation of the `n`-gon has
exactly `n + 14` pentagons: caps joined by a strip of triangular prisms. -/
theorem admits_add_fourteen (n : ℕ) (hn : 13 ≤ n) : Admits n (n + 14) :=
  _root_.Pentagulation.admits_add_fourteen n hn

end Pentagulation.Statement

namespace Pentagulation.Six.Statement

open LowerBridge LowerBridge.Disk in
open scoped Classical in
/-- **Exactly six.**  For every `n ≥ 19` there are exactly six 3-connected pentagulations of
the `n`-gon with `n + 14` pentagons up to isomorphism of maps, with reflections allowed. -/
theorem six_theorem : SixTheorem :=
  _root_.Pentagulation.Six.six_theorem

open scoped Classical in
variable {n p v w : ℕ} {M : SphereMap n p v} {N : SphereMap n p w} in
/-- **Six graphs.**  For every `n ≥ 19` there are six 3-connected pentagulations of the
`n`-gon with `n + 14` pentagons and pairwise non-isomorphic graphs such that every other
one is isomorphic as a map to one of them; so there are also exactly six up to graph
isomorphism. -/
theorem six_graphs_theorem : SixGraphsTheorem :=
  _root_.Pentagulation.Six.six_graphs_theorem

/-- `six_theorem` with `PentMap`, `Isomorphic` and `Classifies` written out in terms of
`SphereMap`, `ThreeConnected` and the permutations of the darts. -/
theorem audit_count (n : ℕ) (hn : 19 ≤ n) :
    ∃ (v : Fin 6 → ℕ) (M : ∀ i, SphereMap n (n + 14) (v i)),
      (∀ i, ThreeConnected (M i).graph) ∧
      (∀ i j, (∃ f : Dart n (n + 14) ≃ Dart n (n + 14),
        (∀ d, f ((M i).reverse d) = (M j).reverse (f d)) ∧
        ((∀ d, f (faceNext n (n + 14) ((M i).reverse d)) =
          faceNext n (n + 14) ((M j).reverse (f d))) ∨
         (∀ d, f (faceNext n (n + 14) ((M i).reverse d)) =
          ((M j).reverse.trans (faceNext n (n + 14))).symm (f d)))) → i = j) ∧
      ∀ (w : ℕ) (A : SphereMap n (n + 14) w), ThreeConnected A.graph →
        ∃ (i : Fin 6) (f : Dart n (n + 14) ≃ Dart n (n + 14)),
          (∀ d, f (A.reverse d) = (M i).reverse (f d)) ∧
          ((∀ d, f (faceNext n (n + 14) (A.reverse d)) =
            faceNext n (n + 14) ((M i).reverse (f d))) ∨
           (∀ d, f (faceNext n (n + 14) (A.reverse d)) =
            ((M i).reverse.trans (faceNext n (n + 14))).symm (f d))) :=
  _root_.Pentagulation.Six.audit_count n hn

/-- `six_graphs_theorem` written out in terms of `SphereMap` and `ThreeConnected`: six maps
with `n + 14` pentagons and pairwise non-isomorphic graphs, and the graph of every such
map is isomorphic to one of theirs. -/
theorem audit_graph_count (n : ℕ) (hn : 19 ≤ n) :
    ∃ (v : Fin 6 → ℕ) (M : ∀ i, SphereMap n (n + 14) (v i)),
      (∀ i, ThreeConnected (M i).graph) ∧
      (∀ i j, Nonempty ((M i).graph ≃g (M j).graph) → i = j) ∧
      ∀ (w : ℕ) (A : SphereMap n (n + 14) w), ThreeConnected A.graph →
        ∃ i, Nonempty (A.graph ≃g (M i).graph) :=
  _root_.Pentagulation.Six.audit_graph_count n hn

end Pentagulation.Six.Statement
