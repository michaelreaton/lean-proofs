import Pentagulation.PentagulationLowerPeelingWitCodes
import Pentagulation.PentagulationLowerPeelingWitSums
import Pentagulation.PentagulationLowerPeelingWitViable
import Pentagulation.PentagulationLowerPeelingWitRestrictions

/-!
# Peeling soundness from the induced dart bound
-/

namespace Pentagulation.LowerBridge

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval from Pentagulation.PentagulationLowerProfiles

namespace Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀)) (tag : V → Bool)

private noncomputable def regionBudget (r : Fin (K.peelCount d₀)) : ℕ :=
  ∑ q ∈ Finset.Ico r.val (K.peelCount d₀),
    if h : q < K.peelCount d₀ then bandSpent hd hreg hprop hk ⟨q, h⟩ else 0

private noncomputable def regionInside (r : Fin (K.peelCount d₀)) : ℕ :=
  ∑ q ∈ Finset.Ico r.val (K.peelCount d₀),
    if h : q < K.peelCount d₀ then bandInside hd hreg hprop hk ⟨q, h⟩ else 0

private noncomputable def leftAt (r : ℕ) : ℕ :=
  if h : r < K.peelCount d₀ then bandLeftCode hd hreg hprop hk tag ⟨r, h⟩ else
    bandRightCode hd tag ⟨K.peelCount d₀ - 1, by simp [peelCount]⟩ % 2

private theorem region_ok (hb : 3 ≤ K.boundaryLength) (htag : K.TagSafe tag)
    (r : Fin (K.peelCount d₀)) :
    RegionOK (Fintype.card V) (bandMiddle hd tag r) (bandNew hd r) (bandRightCode hd tag r)
      (decide (r.val + 1 = K.peelCount d₀)) (bandLeftCode hd hreg hprop hk tag r)
      (bandEndCode hd hreg hprop hk tag r) (bandSpent hd hreg hprop hk r)
      (regionBudget hd hreg hprop hk r) (regionInside hd hreg hprop hk r)
      (leftAt hd hreg hprop hk tag (r.val+1)) := by
  classical
  let m := bandMiddle hd tag r
  let nw := bandNew hd r
  let l := bandLeftCode hd hreg hprop hk tag r
  let e := bandEndCode hd hreg hprop hk tag r
  let b := bandSpent hd hreg hprop hk r
  let q := splitChild m nw l e b
  have hs := band_single_iff hd hreg hprop hk tag r
  have hleft : l / 2 = peelDegree hd hreg hprop hk r (K.linkVertex d₀ (bandLeft hd r).1) := by
    dsimp only [l, bandLeftCode]
    split <;> omega
  have hend : e / 2 = peelDegree hd hreg hprop hk r (K.linkVertex d₀ (bandRight hd r).1) := by
    dsimp only [e, bandEndCode]
    split <;> omega
  have hl := joint_degree_range hd hreg hprop hk r (j := r.val) (.inl rfl)
  have he := joint_degree_range hd hreg hprop hk r (j := r.val+1) (.inr rfl)
  have hci : childInside m nw l e b = bandInside hd hreg hprop hk r :=
    childInside_eq_bandInside hd hreg hprop hk tag hb r
  have hspan : r.val ∈ Finset.Ico r.val (K.peelCount d₀) := Finset.mem_Ico.mpr ⟨le_rfl, r.isLt⟩
  have hq (hn : ¬ BandSingle hd r) : q =
      (peelChild hd hreg hprop hk r hn).peelProfile (peelChildTag hd hreg hprop hk r hn tag)
        (peelChildStart hd hreg hprop hk r hn) := by
    apply profile_ext
    · exact (peelChild_word hd hreg hprop hk tag r hb hn).symm
    · unfold q splitChild b bandSpent peelProfile
      simp only [dite_eq_left hn]
  refine {
    left_min := ?_
    left_single := ?_
    ending_mem := ?_
    ending_single := ?_
    spent_single := ?_
    spent_le := ?_
    euler := ?_
    inside_le := ?_
    last_eq := ?_
    child := ?_
    next := ?_ }
  · rw [hleft]
    by_cases h : BandSingle hd r
    · rw [ite_eq_left (hs.mpr h)]
      exact (hl.1 h).ge
    · rw [ite_eq_right (mt hs.mp h)]
      exact hl.2 h
  · intro h
    rw [hleft]
    exact hl.1 (hs.mp h)
  · simpa only [decide_eq_true_eq] using bandEnding_mem hd hreg hprop hk tag hb r
  · intro h
    rw [hend]
    exact he.1 (hs.mp h)
  · intro h
    exact dite_eq_right (not_not_intro (hs.mp h))
  · have h := Finset.single_le_sum (f := fun q =>
        if h : q < K.peelCount d₀ then bandSpent hd hreg hprop hk ⟨q,h⟩ else 0)
        (fun _ _ => Nat.zero_le _) hspan
    simpa only [regionBudget, dite_eq_left r.isLt] using h
  · intro h
    have hn : ¬ BandSingle hd r := fun hc => Bool.noConfusion ((hs.mpr hc).symm.trans h)
    change 4 * q.rim.length ≤ q.verticesBeforeSubtraction
    rw [hq hn]
    exact profile_euler_le (peelChild_regular hd hreg hprop hk r hn)
      (peelChild_outer hd hreg hprop hk r hn) _
  · change childInside m nw l e b ≤ _
    rw [hci]
    have h := Finset.single_le_sum (f := fun q =>
        if h : q < K.peelCount d₀ then bandInside hd hreg hprop hk ⟨q,h⟩ else 0)
        (fun _ _ => Nat.zero_le _) hspan
    simpa only [regionInside, dite_eq_left r.isLt] using h
  · intro h
    have heq := of_decide_eq_true h
    change childInside m nw l e b = _ ∧ _ = _
    have hico : Finset.Ico r.val (K.peelCount d₀) = {r.val} :=
      (congrArg (Finset.Ico r.val) heq.symm).trans (Nat.Ico_succ_singleton _)
    simp only [hci, regionInside, regionBudget, hico, Finset.sum_singleton, dite_eq_left r.isLt,
      and_self]
  · intro h
    have hn : ¬ BandSingle hd r := fun hc => Bool.noConfusion ((hs.mpr hc).symm.trans h)
    change IsDiskWord (Fintype.card V) q
    rw [hq hn]
    let R := childRegion hd hreg hprop hk r hn
    exact ⟨R.side.Verts, R.side.Darts, R.side.Faces, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, peelChild hd hreg hprop hk r hn,
      peelChildTag hd hreg hprop hk r hn tag, peelChildStart hd hreg hprop hk r hn,
      peelChild_regular hd hreg hprop hk r hn, peelChild_proper hd hreg hprop hk r hn,
      peelChild_tagSafe hd hreg hprop hk r hn tag htag, peelChild_outer hd hreg hprop hk r hn,
      peelChild_card_lt hd hreg hprop hk r hn, rfl⟩
  · by_cases hr : r.val + 1 < K.peelCount d₀
    · rw [leftAt, dite_eq_left hr]
      exact bandLeftCode_next hd hreg hprop hk tag hb r ⟨r.val+1, hr⟩ rfl
    · have hlast : r.val + 1 = K.peelCount d₀ := by have := r.isLt; omega
      have heq : (⟨K.peelCount d₀ - 1, by simp [peelCount]⟩ : Fin (K.peelCount d₀)) = r :=
        Fin.ext (by change K.peelCount d₀ - 1 = r.val; omega)
      rw [leftAt, dite_eq_right hr, heq, bandEndCode_last hd hreg hprop hk tag hb r hlast, Nat.sub_self,
        Nat.zero_add]

include hd hreg hprop hk in
/-- A disk of boundary length at least three yields a witnessing branch of the peeling search. -/
theorem exists_peelWitness (bound : InducedDartBound) (hb : 3 ≤ K.boundaryLength)
    (htag : K.TagSafe tag) : Nonempty (PeelWitness (K.peelProfile tag d₀) (Fintype.card V)) := by
  classical
  let p := K.peelProfile tag d₀
  let R := (K.fanShared d₀).length
  let cnt := K.peelCount d₀
  let left := leftAt hd hreg hprop hk tag
  let ending (r : ℕ) := if h : r < cnt then bandEndCode hd hreg hprop hk tag ⟨r, h⟩ else 0
  let cspent (r : ℕ) := if h : r < cnt then bandSpent hd hreg hprop hk ⟨r,h⟩ else 0
  let inC (r : ℕ) := if h : r < cnt then bandInside hd hreg hprop hk ⟨r,h⟩ else 0
  let J := joints p (K.fanSpent d₀) (K.fanShared d₀) (K.fanOldShared d₀ hd)
  have hJ : K.encounters d₀ hd = J := encounters_eq_joints tag hreg hd hk
  let ci (r : ℕ) :=
    childInside (segMiddle p.rim.tail J[r]! J[r+1]!) (segNew (K.fanOmits d₀) J[r]! J[r+1]!)
      (left r) (ending r) (cspent r)
  have hci (q : ℕ) (hq : q < cnt) : ci q = inC q := by
    dsimp only [ci]
    rw [← hJ]
    have hq' : q < K.peelCount d₀ := hq
    simp only [left, leftAt, ending, cspent, inC, dite_eq_left hq, dite_eq_left hq']
    exact childInside_eq_bandInside hd hreg hprop hk tag hb ⟨q, hq⟩
  have hsub := fanShared_sublist_permitted hreg hprop hd hk htag
  have hold := (fanOldShared_sublist hreg hprop hd hk).length_le
  simp only [fanOldShared, List.length_map, interval, List.length_range] at hold
  refine ⟨{
    spent := K.fanSpent d₀
    omits := K.fanOmits d₀
    shared := K.fanShared d₀
    oldShared := K.fanOldShared d₀ hd
    left := left
    ending := ending
    cspent := cspent
    viable := peelProfile_viable bound hreg hd hb tag
    spent_le := fanSpent_le_surplus hd
    omits_mem := fanOmits_mem_selections tag hreg hprop hd hk
    reused_ge := fanShared_reused_ge hreg hprop hd hk tag
    reused_le_permitted := hsub.length_le
    reused_le := ?_
    shared_mem := mem_selections hsub
    oldShared_mem := fanOldShared_mem_selections tag hreg hprop hd hk
    oldShared_length := List.length_map _
    no_tag := fanShared_no_tag hreg hprop hd hk htag
    no_bad := by
      change NoBad p.rim.tail J
      rw [← hJ]
      exact encounters_no_bad hreg hprop hd hk htag
    left_zero := ?_
    regions := ?_
    budget_sum := ?_
    inside_sum := ?_ }⟩
  · rw [List.length_tail, peelProfile_rim_length]
    omega
  · change leftAt hd hreg hprop hk tag 0 = _
    rw [leftAt, dite_eq_left (show 0 < cnt from Nat.succ_pos R)]
    exact bandLeftCode_zero hd hreg hprop hk tag hb
  · intro r hr
    let q : Fin cnt := ⟨r, Nat.lt_succ_of_le hr⟩
    have h := region_ok hd hreg hprop hk tag hb htag q
    have hlast : (r = R) ↔ q.val + 1 = cnt := by
      change _ ↔ r + 1 = R + 1
      omega
    have hs : (∑ i ∈ Finset.Ico r cnt, ci i) = regionInside hd hreg hprop hk q := by
      unfold regionInside
      apply Finset.sum_congr rfl
      intro i hi
      exact hci i (Finset.mem_Ico.mp hi).2
    change RegionOK _ (segMiddle p.rim.tail J[r]! J[r+1]!)
      (segNew (K.fanOmits d₀) J[r]! J[r+1]!) (segRight p.rim.tail (K.fanOmits d₀) J[r+1]!)
      (decide (r = R)) (left r) (ending r) (cspent r)
      (regionBudget hd hreg hprop hk q) (∑ i ∈ Finset.Ico r cnt, ci i) (left (r+1))
    have hlastb : decide (r = R) = decide (q.val + 1 = cnt) := by
      by_cases hl : r = R
      · exact (decide_eq_true hl).trans (decide_eq_true (hlast.mp hl)).symm
      · exact (decide_eq_false_iff_not.mpr hl).trans
          (decide_eq_false_iff_not.mpr (mt hlast.mpr hl)).symm
    rw [hs, hlastb, ← hJ]
    have hr' : r < K.peelCount d₀ := q.isLt
    have hrc : r < cnt := hr'
    simp only [left, leftAt, ending, cspent, dite_eq_left hr', dite_eq_left hrc]
    exact h
  · change ∑ r ∈ Finset.range cnt, cspent r = _
    exact (Finset.sum_fin_eq_sum_range (bandSpent hd hreg hprop hk)).symm.trans
      (band_budget_sum hd hreg hprop hk)
  · change ∑ r ∈ Finset.range cnt, ci r = _
    have hsum : ∑ r ∈ Finset.range cnt, ci r = ∑ r ∈ Finset.range cnt, inC r :=
      Finset.sum_congr rfl fun r hr => hci r (Finset.mem_range.mp hr)
    rw [hsum]
    exact (Finset.sum_fin_eq_sum_range (bandInside hd hreg hprop hk)).symm.trans
      (band_inside_sum hd hreg hprop hk tag hb)

end Disk

theorem witnessesExist_of_inducedDartBound (bound : InducedDartBound) : WitnessesExist := by
  intro V D F _ _ _ _ _ _ K tag hreg hprop htag d₀ hd hb
  exact Disk.exists_peelWitness hd hreg hprop (Disk.degree_ge_two_of_outer hd hb) tag bound hb htag

theorem peelingSound_of_inducedDartBound : LowerBridge.InducedDartBound → LowerBridge.PeelingSound :=
  fun bound => peelingSound_of_witnesses (witnessesExist_of_inducedDartBound bound)

end Pentagulation.LowerBridge
