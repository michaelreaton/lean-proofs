import Mathlib

/-!
# Three-connected pentagulations with one marked face

This models the definition in the Introduction and §2 of Mikhail Kabenyuk,
*Minimal pentagulations of n-gons*, arXiv:2412.09161v1. The marked face is
the one bounded by the given simple cycle `C_n`. Its darts are indexed by
`Fin n`; the other faces are indexed by `Fin p` and each has five darts.
The graph is finite, undirected and simple, as required in the Introduction.
The vertex permutation has one orbit per vertex. The Euler condition is
the sphere condition in §2, with every undirected edge contributing two darts.

`ThreeConnected` is the paper's definition: there are more than three
vertices and deleting any set of at most two vertices leaves a connected
induced graph. `Admits` counts the unmarked pentagons, including when the
marked face itself is a pentagon, as in the Introduction's dodecahedron.
Taking the least admissible count is the paper's definition of `Pg(n)`.

The correspondence with plane drawings is a classical bridge external to this
file: an orientable rotation system of a connected graph gives a cellular
embedding in a closed orientable surface, obtained by filling each face
orbit with a disk. Euler characteristic two selects the sphere by surface
classification. Removing a point of the marked face gives the required plane
drawing. Conversely, an oriented plane drawing gives the permutations and
Euler identity, and the facial boundaries of a simple 3-connected plane
graph are cycles. Relabeling the finitely many vertices, faces and darts gives
the finite index sets below.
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

/-- Question 8.2 in the spherical rotation-system model of plane pentagulations. -/
def LeastThirteen (p : ℕ) : Prop := IsLeast {q : ℕ | Admits 13 q} p

end Pentagulation
