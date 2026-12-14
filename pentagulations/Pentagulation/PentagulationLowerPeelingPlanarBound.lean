import Pentagulation.PentagulationLowerPeelingPlanarClasses
import Pentagulation.PentagulationLowerPeelingPlanarStatement

/-!
# The planar edge bound on a disk

`inducedDartBound` proves the frozen statement `LowerBridge.InducedDartBound`: in a
combinatorial disk, a set `S` of `t ≥ 3` vertices spans at most `3t - 6` edges.

Write `H` for the darts with both ends in `S`, `E = |H| / 2`, and `Q` for the number of
classes of faces (outer face included) joined across darts outside `H`.

1. Euler's formula and connectedness: the cycles of the whole disk are exactly the
   coboundaries (`exists_cob_eq`; dimension count against `Disk.euler`).
2. A cycle of `H` is a coboundary of a face function constant across darts outside `H`,
   that is of a function on the `Q` classes; the constants give a kernel, so the cycle space
   of `H`, of dimension at least `E - t + 1`, has dimension at most `Q - 1`.
3. With two classes or more, each class carries at least three darts of `H`
   (`three_mul_card_le`), so `3 Q ≤ 2 E`.

From `E ≤ t + Q - 2`: one class gives `E ≤ t - 1`, more give `E ≤ 3 t - 6`.
-/

namespace Pentagulation.LowerBridge.PlanarBound

open Module Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

/-- The cycles of a disk are the coboundaries. -/
theorem exists_cob_eq [DecidableEq V] [DecidableEq D] {y : D → ZMod 2}
    (hy : y ∈ edgeSpace K univ) (hbd : bd K y = 0) : ∃ x, cob K x = y := by
  obtain ⟨R, hR⟩ := exists_reps K
  let f := (bd K).domRestrict (edgeSpace K univ)
  let g := (cob K).codRestrict (edgeSpace K univ) (cob_mem K)
  have hle : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact bd_cob K x
  -- the coboundaries have dimension at least `|F|`
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [finrank_fintype_fun_eq_card, Fintype.card_option, LinearMap.ker_codRestrict] at hg
  have hker : LinearMap.ker (cob K) ≤ Submodule.span (ZMod 2) {(1 : Option F → ZMod 2)} := by
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x none, funext fun f => ?_⟩
    simp [eq_of_cob_eq_zero K hx f none]
  have hker1 := Submodule.finrank_mono hker
  rw [finrank_span_singleton one_ne_zero] at hker1
  -- the cycles have dimension at most `|F|`
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hE := finrank_edgeSpace K hR (H := univ) (fun d _ => mem_univ _)
  rw [card_univ] at hE
  rw [LinearMap.range_domRestrict] at hf
  obtain ⟨d₀, -⟩ := K.outer_nonempty
  have : Nonempty V := ⟨K.tail d₀⟩
  have hsum := finrank_ker_sumL V
  have hrange := Submodule.finrank_mono (ker_sumL_le K)
  have heuler := K.euler
  have heq : LinearMap.range g = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : (⟨y, hy⟩ : edgeSpace K univ) ∈ LinearMap.ker f := hbd
  rw [← heq] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The planar edge bound for the subgraph induced on `S`, counted in darts. -/
theorem induced_card_le [DecidableEq V] [DecidableEq D] (S : Finset V) (hS : 3 ≤ S.card) :
    (univ.filter fun d => K.tail d ∈ S ∧ K.tail (K.reverse d) ∈ S).card ≤
      2 * (3 * S.card - 6) := by
  set H := univ.filter fun d => K.tail d ∈ S ∧ K.tail (K.reverse d) ∈ S with hHdef
  have hmemH (d : D) : d ∈ H ↔ K.tail d ∈ S ∧ K.tail (K.reverse d) ∈ S := by
    simp [H]
  have hH : ∀ d ∈ H, K.reverse d ∈ H := by
    intro d hd
    rw [hmemH, K.reverse_involutive] at *
    exact ⟨hd.2, hd.1⟩
  obtain ⟨R, hR⟩ := exists_reps K
  have hE := finrank_edgeSpace K hR hH
  have hoff (y : D → ZMod 2) (hy : y ∈ edgeSpace K H) (v : V) (hv : v ∉ S) : bd K y v = 0 := by
    rw [bd_apply]
    refine Finset.sum_eq_zero fun d hd => (hy d).2 fun h => hv ?_
    rw [mem_filter] at hd
    exact hd.2 ▸ ((hmemH d).mp h).1
  -- the boundary restricted to `S`
  let fH := ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : S → V)) ∘ₗ
    bd K).domRestrict (edgeSpace K H)
  have hrange : LinearMap.range fH ≤ LinearMap.ker (sumL S) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, sumL_apply]
    show ∑ s : S, bd K y.1 s = 0
    rw [Finset.sum_coe_sort S (fun v => bd K y.1 v),
      Finset.sum_subset (subset_univ S) (fun v _ hv => hoff y.1 y.2 v hv)]
    exact sum_bd K y.2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have : Nonempty S := ⟨⟨v₀, hv₀⟩⟩
  have hsumS := finrank_ker_sumL S
  rw [Fintype.card_coe] at hsumS
  have hrangeS := Submodule.finrank_mono hrange
  have hfH := LinearMap.finrank_range_add_finrank_ker fH
  -- face functions constant across darts outside `H`
  let P : Submodule (ZMod 2) (Option F → ZMod 2) :=
    { carrier := {x | ∀ d, d ∉ H → x (K.face d) = x (K.face (K.reverse d))}
      add_mem' := fun {x w} hx hw d hd => by simp [hx d hd, hw d hd]
      zero_mem' := fun d _ => rfl
      smul_mem' := fun c x hx d hd => by simp [hx d hd] }
  -- cycles of `H` are coboundaries of `P`
  let j := (edgeSpace K H).subtype ∘ₗ (LinearMap.ker fH).subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hjle : LinearMap.range j ≤ P.map (cob K) := by
    rintro _ ⟨z, rfl⟩
    have hy : (z.1.1 : D → ZMod 2) ∈ edgeSpace K H := z.1.2
    have hz : fH z.1 = 0 := z.2
    have hbd : bd K z.1.1 = 0 := by
      funext v
      by_cases hv : v ∈ S
      · exact congrFun hz ⟨v, hv⟩
      · exact hoff _ hy v hv
    obtain ⟨x, hx⟩ := exists_cob_eq K (edgeSpace_mono K (subset_univ H) hy) hbd
    refine ⟨x, fun d hd => ?_, hx⟩
    have := (hy d).2 hd
    rwa [← hx, cob_apply, zmod_add_eq_zero_iff] at this
  have hjrank := Submodule.finrank_mono hjle
  rw [LinearMap.finrank_range_of_inj hj] at hjrank
  -- the constants lie in `P` and have zero coboundary
  have hP : finrank (ZMod 2) (P.map (cob K)) + 1 ≤ finrank (ZMod 2) P := by
    have h := LinearMap.finrank_range_add_finrank_ker ((cob K).domRestrict P)
    rw [LinearMap.range_domRestrict] at h
    have hone : (⟨1, fun d _ => rfl⟩ : P) ∈ LinearMap.ker ((cob K).domRestrict P) := by
      rw [LinearMap.mem_ker]
      funext d
      exact zmod_add_self 1
    have hne : LinearMap.ker ((cob K).domRestrict P) ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hone
      exact one_ne_zero (congrArg Subtype.val hone)
    have := Submodule.one_le_finrank_iff.mpr hne
    omega
  -- the classes
  let rel : Option F → Option F → Prop :=
    fun f g => ∃ d, d ∉ H ∧ K.face d = f ∧ K.face (K.reverse d) = g
  have : Fintype (Quot rel) := Fintype.ofFinite _
  have : DecidableEq (Quot rel) := Classical.decEq _
  have hPle : P ≤ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quot.mk rel)) := by
    intro x hx
    refine ⟨Quot.lift x ?_, rfl⟩
    rintro a b ⟨d, hd, rfl, rfl⟩
    exact hx d hd
  have hPrank := Submodule.finrank_mono hPle
  have hfun := LinearMap.finrank_range_le (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quot.mk rel))
  rw [finrank_fintype_fun_eq_card] at hfun
  have hQ : 0 < Fintype.card (Quot rel) := Fintype.card_pos_iff.mpr ⟨Quot.mk rel none⟩
  by_cases h2 : 2 ≤ Fintype.card (Quot rel)
  · have h3 := three_mul_card_le K H (α := Quot rel) (Quot.mk rel) (fun q => Quot.exists_rep q)
      (fun d hd => Quot.sound ⟨d, hd, rfl, rfl⟩) h2
    omega
  · omega

end Pentagulation.LowerBridge.PlanarBound

namespace Pentagulation.LowerBridge

/-- The planar edge bound: in every combinatorial disk, a set `S` of at least three vertices
spans at most `3 |S| - 6` edges. -/
theorem inducedDartBound : LowerBridge.InducedDartBound := by
  intro V D F _ _ _ _ _ _ K S hS
  exact PlanarBound.induced_card_le K S hS

end Pentagulation.LowerBridge
