import Pentagulation.PentagulationLowerProfiles

/-!
# The bridge from combinatorial disks to the profile search

`PeelingSound` is the statement of peeling soundness: the boundary word of every combinatorial disk whose interior
vertices have degree five, whose bounded faces meet properly and whose tagged
vertices are joined only along the boundary is accepted by `search` at any
depth exceeding its vertex count. It is stated here, not proved. With
`Terminal.tableRows_of_realized` it is the only input the terminal table needs
besides the counting facts of a terminal piece.

A disk is an orientable rotation system with one distinguished outer face, on
a connected graph, with Euler characteristic two counting the outer face.
-/

namespace Pentagulation.LowerBridge

open LowerProfiles

/-- A combinatorial disk. The outer face is `none`; bounded faces are indexed by `F`. -/
structure Disk (V D F : Type) [Fintype V] [Fintype D] [Fintype F] where
  tail : D → V
  reverse : Equiv.Perm D
  reverse_involutive : Function.Involutive reverse
  endpoints_ne : ∀ d, tail d ≠ tail (reverse d)
  unique_dart : Function.Injective fun d => (tail d, tail (reverse d))
  tail_surjective : Function.Surjective tail
  next : Equiv.Perm D
  facial_step : ∀ d, tail (next d) = tail (reverse d)
  vertex_orbit : ∀ d e, tail d = tail e → ∃ k : ℕ, ((next ∘ reverse)^[k]) d = e
  face : D → Option F
  face_next : ∀ d, face (next d) = face d
  face_orbit : ∀ d e, face d = face e → ∃ k : ℕ, (next^[k]) d = e
  face_simple : ∀ d e, face d = face e → tail d = tail e → d = e
  face_surjective : ∀ f, ∃ d, face d = some f
  outer_nonempty : ∃ d, face d = none
  connected : ∀ u w, Relation.ReflTransGen (fun x y => ∃ d, tail d = x ∧ tail (reverse d) = y) u w
  euler : 2 * Fintype.card V + 2 * (Fintype.card F + 1) = Fintype.card D + 4

namespace Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

def degree (v : V) : ℕ := (Finset.univ.filter fun d => K.tail d = v).card

def OnBoundary (v : V) : Prop := ∃ d, K.tail d = v ∧ K.face d = none

def size (f : F) : ℕ := (Finset.univ.filter fun d => K.face d = some f).card

/-- The bounded-face surplus `Σ (|f| - 3)`. -/
def surplus : ℕ := ∑ f, (K.size f - 3)

def boundaryLength : ℕ := (Finset.univ.filter fun d => K.face d = none).card

/-- Boundary codes `2 * degree + tag`, read along the outer face from `d₀`. -/
def boundaryWord (tag : V → Bool) (d₀ : D) : List ℕ :=
  (List.range K.boundaryLength).map fun i =>
    let v := K.tail ((K.next^[i]) d₀)
    2 * K.degree v + if tag v then 1 else 0

/-- Interior vertices have degree five and bounded faces have length at least three. -/
def Regular : Prop :=
  (∀ v, ¬ K.OnBoundary v → K.degree v = 5) ∧ ∀ f, 3 ≤ K.size f

/-- Two bounded faces sharing two distinct vertices share the edge between them. -/
def Proper : Prop :=
  ∀ d e, K.face d ≠ none → K.face e ≠ none → K.face d ≠ K.face e →
    ∀ d' e', K.face d' = K.face d → K.face e' = K.face e →
      K.tail d = K.tail e → K.tail d' = K.tail e' → K.tail d ≠ K.tail d' →
      ∃ x, K.face x = K.face d ∧ K.face (K.reverse x) = K.face e ∧
        ((K.tail x = K.tail d ∧ K.tail (K.reverse x) = K.tail d') ∨
          (K.tail x = K.tail d' ∧ K.tail (K.reverse x) = K.tail d))

/-- An edge between two tagged vertices lies on the outer face. -/
def TagSafe (tag : V → Bool) : Prop :=
  ∀ d, tag (K.tail d) = true → tag (K.tail (K.reverse d)) = true →
    K.face d = none ∨ K.face (K.reverse d) = none

end Disk

/-- Peeling soundness: the statement the terminal table needs from geometry. -/
def PeelingSound : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F]
    (K : Disk V D F) (tag : V → Bool), K.Regular → K.Proper → K.TagSafe tag →
    ∀ d₀, K.face d₀ = none → ∀ depth, Fintype.card V < depth →
      search depth ⟨K.boundaryWord tag d₀, K.surplus⟩ = true

end Pentagulation.LowerBridge
