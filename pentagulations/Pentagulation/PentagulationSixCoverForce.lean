import Pentagulation.PentagulationLowerPeelingWitAssembly
import Pentagulation.PentagulationLowerPeelingPlanarBound

/-!
# Check the actual fan, retaining its unique child

The proof of `forced_of_witness` adapts `step_of_witness` from
LowerPeelingWitness. We test the actual fan before existentially
forgetting its position in the list. Normalization is used only to
exclude other branches.
-/
namespace Pentagulation.LowerProfiles

open private selections interval fans splits fill Segment Fan Fan.segments Fan.left Fan.budget Fan.inside Segment.newRim Split VertexCode.radialCost
  VertexCode.tagged Segment.mk Split.mk Fan.mk from Pentagulation.PentagulationLowerProfiles
open private Pentagulation.LowerProfiles.segments
  from Pentagulation.PentagulationLowerProfiles

namespace PeelingSearch

open LowerBridge

def forced (p : Profile) (s : ℕ) (l : List ℕ) : Bool :=
  !p.viable || (fans p).all (fun f =>
    ((Fan.segments f).length == 1 && (Fan.budget f) == s && (Fan.segments f).map Segment.newRim == [l]) ||
    !fill (fun q => search 15 q.normalize) (Fan.segments f) (Fan.left f) (Fan.budget f) (Fan.inside f))

def newSlots (p : Profile) (spent : ℕ) (omits : List ℕ) :=
  segNew omits (0,0) (slots p spent + 1, p.rim.tail.length - 1)

theorem forced_of_witness {p : Profile} {b : ℕ} {l : List ℕ}
    (test : forced p b l = true) (W : PeelWitness p 15) :
    W.shared = [] ∧ p.surplus - W.spent = b ∧ newSlots p W.spent W.omits = l := by
  have sound := soundAt_of_witnesses (witnessesExist_of_inducedDartBound inducedDartBound) 15
  let J := joints p W.spent W.shared W.oldShared
  let R := W.shared.length
  have hJ : J.length = R + 2 := joints_length p W.spent W.shared W.oldShared W.oldShared_length
  let ci (q : ℕ) := childInside (segMiddle p.rim.tail J[q]! J[q + 1]!) (segNew W.omits J[q]! J[q + 1]!)
    (W.left q) (W.ending q) (W.cspent q)
  have key : ∀ k ≤ R + 1, fill (fun q => search 15 q.normalize)
      (segList p.rim.tail W.omits (J.drop (R + 1 - k))) (W.left (R + 1 - k))
      (∑ q ∈ Finset.Ico (R + 1 - k) (R + 1), W.cspent q)
      (∑ q ∈ Finset.Ico (R + 1 - k) (R + 1), ci q) = true := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]
      rw [segList_drop_last p.rim.tail W.omits J (R + 1) (by omega)]
      exact fill_nil _ _
    | succ k ih =>
      have ih := ih (by omega)
      set r := R + 1 - (k + 1) with hr
      have hr1 : R + 1 - k = r + 1 := by omega
      rw [hr1] at ih
      have hreg := W.regions r (by omega)
      rw [segList_drop _ _ _ r (by omega), segOf_eq]
      set B := ∑ q ∈ Finset.Ico (r + 1) (R + 1), W.cspent q
      set I := ∑ q ∈ Finset.Ico (r + 1) (R + 1), ci q
      have hB : ∑ q ∈ Finset.Ico r (R + 1), W.cspent q = W.cspent r + B :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hI : ∑ q ∈ Finset.Ico r (R + 1), ci q = ci r + I :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hlastiff : (segList p.rim.tail W.omits (J.drop (r + 1))).isEmpty = decide (r = R) := by
        have hl := segList_length p.rim.tail W.omits (J.drop (r + 1))
        simp only [List.length_drop, hJ] at hl
        by_cases h : r = R
        · simp only [h, decide_true, List.isEmpty_iff] at hl ⊢
          exact List.eq_nil_of_length_eq_zero (by omega)
        · simp only [h, decide_false, List.isEmpty_eq_false_iff_exists_mem]
          exact List.exists_mem_of_length_pos (by omega)
      have hsle : W.cspent r ≤ W.cspent r + B := Nat.le_add_right _ _
      have hile : ci r ≤ ci r + I := Nat.le_add_right _ _
      have hmem := mem_splits (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
        (segRight p.rim.tail W.omits J[r + 1]!) (decide (r = R)) (W.left r) (W.cspent r + B)
        (ci r + I) (W.ending r) (W.cspent r) hreg.left_min hreg.left_single hreg.ending_mem
        hreg.ending_single (by
          by_cases hs : single (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
          · rw [ite_eq_left hs, hreg.spent_single hs]; omega
          · rw [ite_eq_right hs]; omega) hreg.euler hile (by
          intro h
          have hR : r = R := by simpa using h
          have hempty : Finset.Ico (r + 1) (R + 1) = ∅ := by simp [hR]
          have hB0 : B = 0 := by simp only [B, hempty, Finset.sum_empty]
          have hI0 : I = 0 := by simp only [I, hempty, Finset.sum_empty]
          rw [hB0, hI0]
          exact ⟨rfl, rfl⟩)
      rw [← hreg.next, show W.cspent r + B - W.cspent r = B by omega,
        show ci r + I - ci r = I by omega, ← hlastiff] at hmem
      rw [hB, hI]
      refine fill_cons _ _ _ _ _ _ _ _ _ _ hmem ?_ ih
      by_cases hs : single (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
      · apply search_normalize_edge _ _ 15 (by decide)
        have hl := hreg.left_single hs
        have he := hreg.ending_single hs
        have hsp := hreg.spent_single hs
        simp only [single, Bool.and_eq_true, List.isEmpty_iff] at hs
        unfold splitChild
        rw [hs.1, hs.2, hsp]
        simp [Profile.edge, hl, he]
      · exact search_normalize_of_isDiskWord sound (hreg.child (by simpa using hs))
  have hall := key (R + 1) le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hall
  have hm := mem_fans p W.spent W.omits R W.shared W.oldShared _
    W.spent_le W.omits_mem W.reused_ge W.reused_le_permitted W.reused_le W.shared_mem
    W.oldShared_mem W.no_tag (segments_eq _ _ _ W.no_bad)
  have e1 : p.surplus - W.spent = ∑ q ∈ Finset.Ico 0 (R + 1), W.cspent q := by
    rw [← Finset.range_eq_Ico]; exact W.budget_sum.symm
  have e2 : p.inside + R - (p.rim.head! / 2 - 2 + W.spent) = ∑ q ∈ Finset.Ico 0 (R + 1), ci q := by
    rw [← Finset.range_eq_Ico]; exact W.inside_sum.symm
  simp only [forced,W.viable,Bool.not_true,Bool.false_or,List.all_eq_true] at test
  have good := test _ hm
  have hf : fill (fun q => search 15 q.normalize) (segList p.rim.tail W.omits J)
      (p.rim.tail.head! - 2) (p.surplus - W.spent)
      (p.inside + R - (p.rim.head! / 2 - 2 + W.spent)) = true := by
    rw [← W.left_zero,e1,e2]
    exact hall
  rw [Bool.or_eq_true] at good
  have good := good.resolve_right (by
    intro hn
    change (!fill (fun q => search 15 q.normalize) (segList p.rim.tail W.omits J)
      (p.rim.tail.head! - 2) (p.surplus - W.spent)
      (p.inside + R - (p.rim.head! / 2 - 2 + W.spent))) = true at hn
    rw [hf] at hn
    contradiction)
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  have len : (segList p.rim.tail W.omits J).length = 1 := good.1.1
  rw [segList_length,hJ] at len
  have hs : W.shared = [] := List.length_eq_zero_iff.mp (show R = 0 by omega)
  refine ⟨hs,good.1.2,?_⟩
  have hl : (segList p.rim.tail W.omits J).map Segment.newRim = [l] := good.2
  simp only [J,joints,hs,List.zip_nil_left,List.nil_append,List.cons_append,segList,
    List.map_cons,List.map_nil,List.cons.injEq,and_true] at hl
  exact hl

end PeelingSearch
end Pentagulation.LowerProfiles
