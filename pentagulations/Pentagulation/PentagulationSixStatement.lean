import Pentagulation.PentagulationStatement

/-!
# Exactly six minimum pentagulations: the statement

`Admits n p` says that some three-connected pentagulation of the `n`-gon has
`p` pentagons. Counting minimum pentagulations needs the maps themselves and
a notion of when two of them are the same. This file fixes both.

**Objects.** A `PentMap n p` is exactly what `Admits n p` quantifies over: a
vertex count `v`, a `SphereMap n p v` and a proof that its graph is
`ThreeConnected`. Nothing is added or dropped; `admits_iff` is the bridge.

**Map isomorphism.** All maps with the same `n` and `p` share the dart type
`Dart n p`. Each carries two permutations of it: the edge involution
`reverse` and the rotation `rotation M = faceNext ∘ reverse`, whose orbits are
the darts with a common tail (`SphereMap.vertex_orbit`). A `MapIso M N` is a
bijection of darts that commutes with the edge involutions and carries the
rotation of `M` either to the rotation of `N` (orientation kept) or to its
inverse (orientation reversed, that is, a reflection). This is isomorphism of
combinatorial maps with reflection allowed. It does not have to respect the
labels of vertices or faces. The faces of `M` go to faces of `N`, and when
`5 < n` the marked `n`-gon goes to the marked `n`-gon; both are consequences,
proved later, not assumptions.

**Graph isomorphism.** `GraphIsomorphic` compares only the underlying simple
graphs. A map isomorphism gives a graph isomorphism (proved later). The
converse for three-connected planar graphs is Whitney's theorem; it is not
used and not claimed.

**The count.** `Classifies rep` says that the list `rep` meets every
isomorphism class exactly once: no two entries are isomorphic and every map is
isomorphic to an entry. `ExactlySix n` asks for such a list of length six among
the maps with `n + 14` pentagons, the minimum for `n ≥ 13`.
`ExactlySixGraphs n` is the strong form: six maps whose underlying graphs are
pairwise non-isomorphic, and every map is map-isomorphic to one of them. The
strong form implies the plain one. Once `Isomorphic` is shown to be an
equivalence relation, `ExactlySix n` says that the quotient has exactly six
elements (proved later as a corollary).

The proved theorem names six explicit maps `M₁(n), …, M₆(n)`; this file only
states what they must satisfy.
-/

namespace Pentagulation.Six

/-- The maps that `Admits n p` quantifies over: a three-connected sphere map
with a marked `n`-gon and `p` pentagons, on `v` vertices. -/
structure PentMap (n p : ℕ) where
  v : ℕ
  map : SphereMap n p v
  threeConnected : ThreeConnected map.graph

/-- `Admits` is exactly the existence of such a map (with `n ≥ 3`). -/
theorem admits_iff (n p : ℕ) : Admits n p ↔ 3 ≤ n ∧ Nonempty (PentMap n p) :=
  ⟨fun ⟨hn, v, M, hM⟩ => ⟨hn, ⟨⟨v, M, hM⟩⟩⟩, fun ⟨hn, ⟨A⟩⟩ => ⟨hn, A.v, A.map, A.threeConnected⟩⟩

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
