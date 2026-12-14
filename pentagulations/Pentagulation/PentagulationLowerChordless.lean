import Pentagulation.PentagulationLowerChordlessCorners

/-!
# The chordless branch on an abstract disk

An opened disk without chords and with
Δ ≤ 3 has at most twelve boundary vertices of degree four, that is n ≤ 12.

This file proves it from two hypothesis-free statements:

* `LowerBridge.PeelingSound` (stated in `PentagulationLowerBridge`,
  shared with the chorded branch), and
* `RootsRejected`, the finite condition that `search` rejects every chordless
  root word (its certificate is not part of this library, and the search-free
  lower bound does not use this file).

The root range `n ≤ 10 + 4d`
comes from counting corners (`PentagulationLowerChordlessCorners`) instead
of components of the interior graph. Reading the boundary from a vertex of
degree five (when there is one) makes every root word start with `11`, so no
rotation or reflection of the word is needed.

Hypotheses, with what discharges them for the opened disk `H` of a
counterexample (`SphereMap.openedDisk`):
* `K.Regular`: `SphereMap.openedDisk_regular` (degrees in H; faces
  are interior primal vertices, degree ≥ 3);
* `K.Proper`: `SphereMap.openedDisk_proper`;
* boundary degrees four or five: `SphereMap.openedDisk_degree` with
  `openedDisk_onBoundary_iff` (B-faces 4, special faces 5);
* chordless, as `TagSafe` for the boundary tag:
  `SphereMap.openedDisk_tagSafe` from `SphereMap.RimChordless`;
* `surplus + s ≤ 3` (Δ ≤ 3, where Δ = d + s):
  `SphereMap.opened_surplus_add_marked` with `card_rimPentagons` and
  `sum_dartDegree_sub_three` for `p < n + 14`.
-/

namespace Pentagulation.LowerBridge

open LowerProfiles
open scoped Classical

/-- Rim code of a boundary vertex in a chordless root: degree five or four, tagged. -/
def rootCode (b : Bool) : ℕ := if b then 11 else 9

/-- `search` rejects, at every depth, every boundary word of a chordless disk
with `d + s ≤ 3` and `13 ≤ n ≤ 10 + 4d` that starts at a degree-five
vertex when there is one. The word lists `true` for degree five. -/
def RootsRejected : Prop :=
  ∀ s d n : ℕ, d + s ≤ 3 → 13 ≤ n → n ≤ 10 + 4 * d →
    ∀ bits : List Bool, bits.length = n + s → bits.count true = s →
      (0 < s → bits.head? = some true) →
        ∀ depth, search depth ⟨bits.map rootCode, d⟩ = false

namespace Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

omit [DecidableEq D] in
/-- The boundary word read from `d₀`, as degree-five flags. -/
theorem boundaryWord_eq_map_rootCode
    (hdeg : ∀ v, K.OnBoundary v → K.degree v = 4 ∨ K.degree v = 5)
    (d₀ : D) (h₀ : K.face d₀ = none) :
    K.boundaryWord (fun v => decide (K.OnBoundary v)) d₀ =
      (List.ofFn fun i : Fin K.boundaryLength =>
        decide (K.degree (K.boundaryIndex d₀ h₀ i).val = 5)).map rootCode := by
  rw [K.boundaryWord_ofFn _ d₀ h₀, List.map_ofFn]
  congr 1
  funext i
  have hb := (K.mem_boundaryVertices _).mp (K.boundaryIndex d₀ h₀ i).property
  simp only [Function.comp_apply, rootCode, decide_eq_true hb, ite_true]
  rcases hdeg _ hb with h | h <;> simp [h]

omit [DecidableEq D] in
/-- The degree-five flags along the boundary count the degree-five boundary vertices. -/
theorem count_true_flags (d₀ : D) (h₀ : K.face d₀ = none) :
    (List.ofFn fun i : Fin K.boundaryLength =>
        decide (K.degree (K.boundaryIndex d₀ h₀ i).val = 5)).count true =
      (K.boundaryOfDegree 5).card := by
  rw [List.count_ofFn]
  refine Finset.card_bij (fun i _ => (K.boundaryIndex d₀ h₀ i).val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
    exact Finset.mem_filter.mpr ⟨(K.boundaryIndex d₀ h₀ i).property, hi⟩
  · intro i _ j _ h
    exact (K.boundaryIndex d₀ h₀).injective (Subtype.ext h)
  · intro v hv
    obtain ⟨hb, h5⟩ := Finset.mem_filter.mp hv
    obtain ⟨i, hi⟩ := (K.boundaryIndex d₀ h₀).surjective ⟨v, hb⟩
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hi, h5]

/-- **The chordless branch on a disk**: a chordless disk with
interior degrees five, boundary degrees four or five, proper faces and
`d + s ≤ 3` has at most twelve boundary vertices of degree four. -/
theorem card_boundaryOfDegree_four_le_twelve (sound : PeelingSound) (roots : RootsRejected)
    (hreg : K.Regular) (hprop : K.Proper)
    (hdeg : ∀ v, K.OnBoundary v → K.degree v = 4 ∨ K.degree v = 5)
    (hchord : K.TagSafe fun v => decide (K.OnBoundary v))
    (hDelta : K.surplus + (K.boundaryOfDegree 5).card ≤ 3) :
    (K.boundaryOfDegree 4).card ≤ 12 := by
  by_contra hlt
  have hn := K.three_mul_card_four_le hreg hdeg hchord
  obtain ⟨hm, -⟩ := K.boundaryLength_eq_four_add_five hdeg
  -- Start the boundary walk at a vertex of degree five when there is one.
  obtain ⟨d₀, h₀, hstart⟩ : ∃ d₀, K.face d₀ = none ∧
      (0 < (K.boundaryOfDegree 5).card → K.degree (K.tail d₀) = 5) := by
    by_cases hs : 0 < (K.boundaryOfDegree 5).card
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp hs
      obtain ⟨hb, h5⟩ := Finset.mem_filter.mp hv
      obtain ⟨d, hd, hf⟩ := (K.mem_boundaryVertices v).mp hb
      exact ⟨d, hf, fun _ => hd ▸ h5⟩
    · obtain ⟨d, hd⟩ := K.outer_nonempty
      exact ⟨d, hd, fun h => (hs h).elim⟩
  have hacc := sound V D F K (fun v => decide (K.OnBoundary v)) hreg hprop hchord d₀ h₀
    (Fintype.card V + 1) (Nat.lt_succ_self _)
  rw [K.boundaryWord_eq_map_rootCode hdeg d₀ h₀] at hacc
  refine absurd hacc ?_
  rw [roots (K.boundaryOfDegree 5).card K.surplus (K.boundaryOfDegree 4).card
    (by omega) (by omega) (by omega) _ (by rw [List.length_ofFn]; omega) (K.count_true_flags d₀ h₀) ?_]
  · decide
  · intro hs
    have hpos : 0 < K.boundaryLength := by omega
    have h0 : (K.boundaryIndex d₀ h₀ ⟨0, hpos⟩).val = K.tail d₀ := by
      rw [K.boundaryIndex_val]
      rfl
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hpos, h0, hstart hs]

end Disk

end Pentagulation.LowerBridge
