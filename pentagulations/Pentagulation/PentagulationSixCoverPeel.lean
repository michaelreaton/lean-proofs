import Pentagulation.PentagulationSixCoverAfter
import Pentagulation.PentagulationSixCoverTrail
import Pentagulation.PentagulationSixCoverActual

/-!
# The geometric content of a forced step
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk LowerProfiles.PeelingSearch
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d : D}
  {p : LowerProfiles.Profile} {b : ℕ} {l : List ℕ}

structure Reads (K : Disk V D F) (d : D) (p : LowerProfiles.Profile) : Prop where
  reg : K.Regular
  prop : K.Proper
  outer : K.face d = none
  word : bare K d = p

namespace Reads

theorem len (t : Reads K d p) : K.boundaryLength = p.rim.length := by
  rw [← t.word,bare_length]

theorem card (t : Reads K d p) : Fintype.card V = p.rim.length + p.inside := by
  rw [← t.word,bare_length]
  have hh : (bare K d).inside = K.interiorVertices.card :=
    K.inside_profile (fun _ => false) d t.outer t.reg
  rw [hh,add_comm,K.card_interior_add_boundary]

theorem shift_at (t : Reads K d p) {k : ℕ} (h : k < p.rim.length) :
    Reads K ((K.next^[k]) d) (shift p k) := by
  refine ⟨t.reg,t.prop,(K.face_iterate ..).trans t.outer,?_⟩
  rw [← t.word]
  exact profile_ext (K.boundaryWord_rotate (fun _ => false) d t.outer k (h.le.trans_eq t.len.symm)) rfl

theorem actual (t : Reads K d p) (len : 4 ≤ p.rim.length) (size : Fintype.card V ≤ 15)
    (test : forced p b l = true) :
    K.fanShared d = [] ∧ K.surplus - K.fanSpent d = b ∧
    newSlots (bare K d) (K.fanSpent d) (K.fanOmits d) = l := by
  have hb : 3 ≤ K.boundaryLength := by rw [t.len]; omega
  obtain ⟨W,hw,ho,hs⟩ := actual_peelWitness t.outer t.reg t.prop
    (degree_ge_two_of_outer t.outer hb) (fun _ => false) inducedDartBound hb (by simp [TagSafe])
  rw [← t.word] at test
  have h := forced_of_witness test (W.mono size)
  change W.shared = [] ∧ K.surplus - W.spent = b ∧ newSlots (bare K d) W.spent W.omits = l at h
  rwa [hs,hw,ho] at h

end Reads

section
variable (hd : K.face d = none) (reg : K.Regular) (prop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d)) (r : Fin (K.peelCount d)) (ns : ¬ BandSingle hd r)

theorem endpoints (one : K.peelCount d = 1) :
    bandLeft hd r = (0,0) ∧ bandRight hd r = (K.linkLen d,K.boundaryLength - 2) := by
  have hr : r.val = 0 := by have := r.isLt; omega
  rw [hr,bandLeft_zero]
  have := bandRight_last hd
  rw [one] at this
  exact ⟨rfl,this⟩

theorem after_peel (hb : 4 ≤ K.boundaryLength) (one : K.peelCount d = 1) :
    After (childRegion hd reg prop hk r ns).side (childLength_ge_three hd reg prop hk r ns)
      d (peelChildStart hd reg prop hk r ns) := by
  have hb' : 3 ≤ K.boundaryLength := by omega
  refine ⟨⟨?_,no_return reg hb'⟩,reg,hb',hd,peelChild_outer ..,?_⟩
  · intro z
    rw [← peelKeeps_iff_side hd reg prop hk ns]
    constructor
    · intro h
      exact ⟨peelKeeps_off_pivot hd reg prop hk h,peelKeeps_off_pivot hd reg prop hk
        ((peelKeeps_reverse_iff hd reg prop hk).mpr h)⟩
    · rintro ⟨ht,hh⟩
      obtain ⟨s,hs⟩ := peelKeeps_cover hd reg prop hk hb' ht hh
      have he : s = r := Fin.ext (by have := s.isLt; have := r.isLt; omega)
      exact he ▸ hs
  · intro k h
    let R := childRegion hd reg prop hk r ns
    obtain ⟨hl,hr⟩ := endpoints hd r one
    have h₁ : k < (bandRight hd r).2 - (bandLeft hd r).2 := by rw [hr,hl]; dsimp; omega
    have h₂ : k < PeelBand.length (bandLeft hd r) (bandRight hd r) := by
      unfold PeelBand.length; omega
    unfold peelChildStart
    rw [Fence.Side.disk_outer_iterate _ _ h₂]
    exact (R.old_dart _ h₁).trans (by change (K.next^[(bandLeft hd r).2 + 1 + k]) d = _; rw [hl]; exact congrArg (fun i => (K.next^[i]) d) (show 0 + 1 + k = k + 1 by omega))

theorem child_word (hb : 4 ≤ K.boundaryLength) (one : K.peelCount d = 1)
    (cost : K.surplus - K.fanSpent d = b)
    (new : newSlots (bare K d) (K.fanSpent d) (K.fanOmits d) = l) :
    bare (peelChild hd reg prop hk r ns) (peelChildStart hd reg prop hk r ns) =
      child (bare K d) b l := by
  have hb' : 3 ≤ K.boundaryLength := by omega
  let tag := fun _ : V => false
  have hw := peelChild_word hd reg prop hk tag r hb' ns
  have ht : peelChildTag hd reg prop hk r ns tag = fun _ => false := by
    funext z; simp [peelChildTag,tag]
  rw [ht] at hw
  have he : (univ : Finset (Fin (K.peelCount d))) = {r} := by
    ext j; exact iff_of_true (mem_univ _) (mem_singleton.mpr
      (Fin.ext (by have := j.isLt; have := r.isLt; omega)))
  have hs := band_budget_sum hd reg prop hk
  rw [he,sum_singleton,cost] at hs
  obtain ⟨hl,hr⟩ := endpoints hd r one
  have hm : (K.peelProfile tag d).rim.tail.length - 1 = K.boundaryLength - 2 := by
    rw [List.length_tail,peelProfile_rim_length,Nat.sub_sub]
  have hnew : bandNew hd r = l := by
    unfold bandNew
    rw [hl,hr,← hm,← slots_fanSpent tag reg hd hk]
    exact new
  have hleft : bandLeftCode hd reg prop hk tag r = (K.peelProfile tag d).rim.tail.head! - 2 := by
    have eq : r = ⟨0,by omega⟩ := Fin.ext (by have := r.isLt; change r.val = 0; omega)
    rw [eq]; exact bandLeftCode_zero hd reg prop hk tag hb'
  have hend : bandEndCode hd reg prop hk tag r =
      (K.peelProfile tag d).rim.tail[(K.peelProfile tag d).rim.tail.length - 1]! - 2 := by
    rw [bandEndCode_last hd reg prop hk tag hb' r (by have := r.isLt; omega)]
    unfold bandRightCode segRight
    rw [hr,hm]
    have hn : 1 ≤ K.linkLen d := by rw [← slots_fanSpent tag reg hd hk]; omega
    simp only [radialCost_fanOmits hd hn le_rfl,radial_link_last hd,ite_true]
  apply profile_ext
  · rw [show (bare (peelChild hd reg prop hk r ns) (peelChildStart hd reg prop hk r ns)).rim =
        _ from hw, hnew,hleft,hend]
    unfold bandMiddle segMiddle
    rw [hl,hr,← hm]
    simp only [Nat.sub_zero,Nat.sub_sub]
    rfl
  · unfold bandSpent at hs
    rw [dite_eq_left ns] at hs
    exact hs

end

theorem Reads.peel (t : Reads K d p) (len : 4 ≤ p.rim.length) (size : Fintype.card V ≤ 15)
    (test : forced p b l = true) :
    ∃ (m : ℕ) (C : K.Fence m) (S : C.Side) (hm : 3 ≤ m) (x : S.Darts),
      After S hm d x ∧ Reads (S.disk hm) x (child p b l) := by
  obtain ⟨s,hb,hl⟩ := t.actual len size test
  have one : K.peelCount d = 1 := by simp [peelCount,s]
  let r : Fin (K.peelCount d) := ⟨0,by omega⟩
  have len' : 4 ≤ K.boundaryLength := by rwa [t.len]
  have hk := degree_ge_two_of_outer t.outer (by omega)
  have ns : ¬ BandSingle t.outer r := by
    obtain ⟨hu,hv⟩ := endpoints t.outer r one
    intro he
    have h := he.2
    rw [hu,hv] at h
    dsimp at h; omega
  rw [← t.word]
  exact ⟨_,_,_,_,_,after_peel t.outer t.reg t.prop hk r ns len' one,
    peelChild_regular t.outer t.reg t.prop hk r ns,peelChild_proper t.outer t.reg t.prop hk r ns,
    peelChild_outer t.outer t.reg t.prop hk r ns,child_word t.outer t.reg t.prop hk r ns len' one hb hl⟩

end Pentagulation.Six.Cover
