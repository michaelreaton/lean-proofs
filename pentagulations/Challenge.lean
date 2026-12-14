import Mathlib

/-!
# Minimum 3-connected pentagulations of an n-gon: statements

M. Kabenyuk, *Minimal pentagulations of n-gons*, arXiv:2412.09161v1.  A pentagulation of an
`n`-gon is a connected plane graph with one marked face bounded by an `n`-cycle and all other
faces pentagons; `Pg(n)` is the least number of pentagons among the simple 3-connected ones, and
Questions 8.1 and 8.2 ask for it when `n ≥ 13`.  Here a pentagulation is a spherical rotation
system: a `SphereMap n p v` has the darts `Dart n p` of the marked `n`-face and of `p` pentagons,
an edge reversal, tails in `Fin v`, one rotation orbit per vertex and Euler characteristic two.
`ThreeConnected` asks for more than three vertices and connectivity after deleting any two or
fewer, and `Admits n p` for `n ≥ 3` and such a map whose graph is 3-connected.  The passage
between rotation systems and plane drawings is classical and is not formalised.

`PentMap n p` packages one such map.  `Isomorphic` is isomorphism of maps with reflections
allowed: a bijection of darts that commutes with reversal and preserves every vertex rotation or
reverses every one.  `GraphIsomorphic` compares only the underlying simple graphs.
`ExactlySix n` says that six maps with `n + 14` pentagons meet every isomorphism class exactly
once, and `ExactlySixGraphs n` that the graphs of six such maps are pairwise non-isomorphic and
every map is isomorphic to one of them.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace Pentagulation

/-- A dart is specified by its face and its position on that face. -/
abbrev Dart (n p : ℕ) := Fin n ⊕ (Fin p × Fin 5)

/-- The successor in an oriented facial boundary. -/
def faceNext (n p : ℕ) : Equiv.Perm (Dart n p) :=
  (finRotate n).sumCongr ((Equiv.refl (Fin p)).prodCongr (finRotate 5))

/-- An orientable rotation system with one marked face and Euler characteristic two. -/
structure SphereMap (n p v : ℕ) where
  tail : Dart n p → Fin v
  reverse : Equiv.Perm (Dart n p)
  reverse_involutive : Function.Involutive reverse
  endpoints_ne : ∀ d, tail d ≠ tail (reverse d)
  unique_dart : Function.Injective (fun d => (tail d, tail (reverse d)))
  tail_surjective : Function.Surjective tail
  facial_step : ∀ d, tail (faceNext n p d) = tail (reverse d)
  vertex_orbit : ∀ d e, tail d = tail e →
    ∃ k : ℕ, ((faceNext n p ∘ reverse)^[k]) d = e
  boundary_simple : Function.Injective (fun i => tail (Sum.inl i))
  pentagons_simple : ∀ f : Fin p, Function.Injective (fun i => tail (Sum.inr (f, i)))
  euler : 2 * v + 2 * (p + 1) = n + 5 * p + 4

/-- The underlying simple graph forgets the cyclic ordering of the darts. -/
def SphereMap.graph {n p v : ℕ} (M : SphereMap n p v) : SimpleGraph (Fin v) where
  Adj u w := ∃ d, M.tail d = u ∧ M.tail (M.reverse d) = w
  symm := ⟨by
    rintro u w ⟨d, hd, hd'⟩
    exact ⟨M.reverse d, hd', by rw [M.reverse_involutive d, hd]⟩⟩
  loopless := ⟨by
    rintro u ⟨d, hd, hd'⟩
    exact M.endpoints_ne d (hd.trans hd'.symm)⟩

/-- The order and deletion tests encode the paper's three-connectivity clause. -/
def ThreeConnected {v : ℕ} (G : SimpleGraph (Fin v)) : Prop :=
  3 < v ∧ ∀ removed : Finset (Fin v), removed.card ≤ 2 →
    (G.induce {x | x ∉ removed}).Connected

/-- There exists a three-connected pentagulation with `p` unmarked faces. -/
def Admits (n p : ℕ) : Prop :=
  3 ≤ n ∧ ∃ v, ∃ M : SphereMap n p v, ThreeConnected M.graph

end Pentagulation

namespace Pentagulation.Six

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The maps that `Admits n p` quantifies over: a three-connected sphere map
with a marked `n`-gon and `p` pentagons, on `v` vertices. -/
structure PentMap (n p : ℕ) where
  v : ℕ
  map : SphereMap n p v
  threeConnected : ThreeConnected map.graph

/-- The rotation of a map: the cyclic order of the darts at each vertex. -/
def rotation {n p v : ℕ} (M : SphereMap n p v) : Equiv.Perm (Dart n p) :=
  M.reverse.trans (faceNext n p)

/-- An isomorphism of maps, reflection allowed. -/
structure MapIso {n p v w : ℕ} (M : SphereMap n p v) (N : SphereMap n p w) where
  dart : Dart n p ≃ Dart n p
  reverse_comm : ∀ d, dart (M.reverse d) = N.reverse (dart d)
  rotation_comm : (∀ d, dart (rotation M d) = rotation N (dart d)) ∨
    (∀ d, dart (rotation M d) = (rotation N).symm (dart d))

/-- Two counted maps are isomorphic as maps, reflection allowed. -/
def Isomorphic {n p : ℕ} (A B : PentMap n p) : Prop := Nonempty (MapIso A.map B.map)

/-- Two counted maps have isomorphic underlying simple graphs. -/
def GraphIsomorphic {n p : ℕ} (A B : PentMap n p) : Prop :=
  Nonempty (A.map.graph ≃g B.map.graph)

/-- The list `rep` meets every isomorphism class of maps exactly once. -/
def Classifies {n p k : ℕ} (rep : Fin k → PentMap n p) : Prop :=
  (∀ i j, Isomorphic (rep i) (rep j) → i = j) ∧ ∀ A : PentMap n p, ∃ i, Isomorphic A (rep i)

/-- Exactly six minimum pentagulations of the `n`-gon up to isomorphism. -/
def ExactlySix (n : ℕ) : Prop :=
  ∃ rep : Fin 6 → PentMap n (n + 14), Classifies rep

/-- The strong form: the six representatives have pairwise non-isomorphic
graphs, and every minimum map is map-isomorphic to one of them. -/
def ExactlySixGraphs (n : ℕ) : Prop :=
  ∃ rep : Fin 6 → PentMap n (n + 14),
    (∀ i j, GraphIsomorphic (rep i) (rep j) → i = j) ∧
    ∀ A : PentMap n (n + 14), ∃ i, Isomorphic A (rep i)

/-- The target theorem. -/
def SixTheorem : Prop := ∀ n, 19 ≤ n → ExactlySix n

/-- The target theorem in its strong form. -/
def SixGraphsTheorem : Prop := ∀ n, 19 ≤ n → ExactlySixGraphs n

end Pentagulation.Six

namespace Pentagulation.Hand.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **Exact value.** For `n ≥ 13`, the least number of pentagons in a
pentagulation of the `n`-gon is `n + 14`. -/
theorem isLeast_add_fourteen (n : ℕ) (hn : 13 ≤ n) : IsLeast {p | Admits n p} (n + 14) := by
  sorry

/-- **Lower bound.** For `n ≥ 13`, a pentagulation of the `n`-gon has at least
`n + 14` pentagons. -/
theorem add_fourteen_le (n p : ℕ) (hn : 13 ≤ n) (h : Admits n p) : n + 14 ≤ p := by
  sorry

end Pentagulation.Hand.Statement

namespace Pentagulation.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **Upper bound.**  For `n ≥ 13` some 3-connected pentagulation of the `n`-gon has
exactly `n + 14` pentagons: caps joined by a strip of triangular prisms. -/
theorem admits_add_fourteen (n : ℕ) (hn : 13 ≤ n) : Admits n (n + 14) := by
  sorry

end Pentagulation.Statement

namespace Pentagulation.Six.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open scoped Classical in
/-- **Exactly six.**  For every `n ≥ 19` there are exactly six 3-connected pentagulations of
the `n`-gon with `n + 14` pentagons up to isomorphism of maps, with reflections allowed. -/
theorem six_theorem : SixTheorem := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open scoped Classical in
variable {n p v w : ℕ} {M : SphereMap n p v} {N : SphereMap n p w} in
/-- **Six graphs.**  For every `n ≥ 19` there are six 3-connected pentagulations of the
`n`-gon with `n + 14` pentagons and pairwise non-isomorphic graphs such that every other
one is isomorphic as a map to one of them; so there are also exactly six up to graph
isomorphism. -/
theorem six_graphs_theorem : SixGraphsTheorem := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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
            ((M i).reverse.trans (faceNext n (n + 14))).symm (f d))) := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- `six_graphs_theorem` written out in terms of `SphereMap` and `ThreeConnected`: six maps
with `n + 14` pentagons and pairwise non-isomorphic graphs, and the graph of every such
map is isomorphic to one of theirs. -/
theorem audit_graph_count (n : ℕ) (hn : 19 ≤ n) :
    ∃ (v : Fin 6 → ℕ) (M : ∀ i, SphereMap n (n + 14) (v i)),
      (∀ i, ThreeConnected (M i).graph) ∧
      (∀ i j, Nonempty ((M i).graph ≃g (M j).graph) → i = j) ∧
      ∀ (w : ℕ) (A : SphereMap n (n + 14) w), ThreeConnected A.graph →
        ∃ i, Nonempty (A.graph ≃g (M i).graph) := by
  sorry

end Pentagulation.Six.Statement
