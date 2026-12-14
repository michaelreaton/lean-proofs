import Pentagulation.PentagulationHandSix

/-!
# Hand proof of the pentagulation bound: a leaf with six interior vertices

In the chorded branch, both terminal leaves have exactly six
interior vertices, every rim vertex of the opened disk has degree four, and the
two cut ends of a leaf have degree two or three in the leaf. With the disk
identity `j = 6 + 2D + Σ (deg u - 4)` this leaves two leaf types: ends `(3,3)`
with face surplus `1`, or ends `(2,2)` with face surplus `2`
(`leaf_types_of_six`). The mixed case `(2,3)` fails by parity.

`LeafRimBound` is the equality case of the six-vertex lemma:
such a leaf has at most seven rim vertices, and at most six when both ends
have degree three. It is stated here as a hypothesis, not an axiom, and
proved in `PentagulationHandGaps` (`leafRimBound`) from the spoke-word bounds
of `Word.leaf_word_bound`, against the `2 (b - 2) + (q - 2) + (r - 2)` spokes
the rim needs.
-/

namespace Pentagulation.Hand

open LowerBridge
open scoped Classical

/-- **The leaf rim bound** (proved as `leafRimBound` in `PentagulationHandGaps`).
A chordless disk as in `LeafSix` with exactly
six interior vertices has at most seven rim vertices, and at most six if both
exceptional ends have degree three. -/
def LeafRimBound : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F),
    K.Regular → K.Proper → Chordless K → 3 ≤ K.boundaryLength →
    ∀ e₁ e₂, RimEdge K e₁ e₂ →
    (∀ u, K.OnBoundary u → u ≠ e₁ → u ≠ e₂ → 4 ≤ K.degree u) →
    K.interiorVertices.card = 6 →
    K.boundaryLength ≤ 7 ∧ (K.degree e₁ = 3 → K.degree e₂ = 3 → K.boundaryLength ≤ 6)

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

omit [DecidableEq D] in
/-- The rim degree sum when all rim vertices but `x ≠ y` have degree four. -/
theorem sum_boundary_degree_two_ends {x y : V} (hxy : x ≠ y) (hx : K.OnBoundary x)
    (hy : K.OnBoundary y) (hdeg : ∀ u, K.OnBoundary u → u ≠ x → u ≠ y → K.degree u = 4) :
    ∑ u ∈ K.boundaryVertices, K.degree u =
      K.degree x + K.degree y + 4 * (K.boundaryLength - 2) := by
  have hxB : x ∈ K.boundaryVertices := (K.mem_boundaryVertices x).mpr hx
  have hyB : y ∈ K.boundaryVertices.erase x :=
    Finset.mem_erase.mpr ⟨fun h => hxy h.symm, (K.mem_boundaryVertices y).mpr hy⟩
  have hrest : ∑ u ∈ (K.boundaryVertices.erase x).erase y, K.degree u =
      4 * ((K.boundaryVertices.erase x).erase y).card := by
    rw [Finset.sum_const_nat, mul_comm]
    intro u hu
    obtain ⟨huy, hu'⟩ := Finset.mem_erase.mp hu
    obtain ⟨hux, hub⟩ := Finset.mem_erase.mp hu'
    exact hdeg u ((K.mem_boundaryVertices u).mp hub) hux huy
  have hcard : ((K.boundaryVertices.erase x).erase y).card = K.boundaryLength - 2 := by
    rw [Finset.card_erase_of_mem hyB, Finset.card_erase_of_mem hxB, K.card_boundaryVertices]
    omega
  rw [← Finset.add_sum_erase _ _ hxB, ← Finset.add_sum_erase _ _ hyB, hrest, hcard]
  ring

omit [DecidableEq D] in
/-- **Leaf types.** A disk with six interior vertices of degree five whose rim
vertices all have degree four except two ends of degree two or three is of
type `(3,3)` with surplus one or of type `(2,2)` with surplus two. -/
theorem leaf_types_of_six (hreg : K.Regular) (h6 : K.interiorVertices.card = 6)
    {x y : V} (hxy : x ≠ y) (hx : K.OnBoundary x) (hy : K.OnBoundary y)
    (hdeg : ∀ u, K.OnBoundary u → u ≠ x → u ≠ y → K.degree u = 4)
    (hx₂ : 2 ≤ K.degree x) (hx₃ : K.degree x ≤ 3) (hy₂ : 2 ≤ K.degree y) (hy₃ : K.degree y ≤ 3) :
    (K.degree x = 3 ∧ K.degree y = 3 ∧ K.surplus = 1) ∨
      (K.degree x = 2 ∧ K.degree y = 2 ∧ K.surplus = 2) := by
  have he := K.euler_interior_add_four_mul_boundary hreg
  rw [sum_boundary_degree_two_ends K hxy hx hy hdeg, h6] at he
  have hb : 2 ≤ K.boundaryLength := K.boundaryLength_ge_two
  omega

end Pentagulation.Hand
