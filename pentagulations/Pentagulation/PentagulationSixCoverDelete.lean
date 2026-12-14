import Pentagulation.PentagulationSixCoverLift
import Pentagulation.PentagulationLowerPeelingWitAssembly

/-!
# Deletion of a single boundary vertex

When the fan has only one child its kept darts are precisely those
avoiding the pivot. A vertex distinct from the pivot loses at most one
outgoing dart. The child rotation skips exactly that dart.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {m : ℕ} {C : K.Fence m} {S : C.Side} {v : V}

structure Deletes (S : C.Side) (v : V) : Prop where
  kept : ∀ d, S.keeps d ↔ K.tail d ≠ v ∧ K.tail (K.reverse d) ≠ v
  turn : ∀ d, K.next (K.reverse d) ≠ d

namespace Deletes
variable (t : Deletes S v)
include t

theorem off (x : S.Darts) : K.tail x.val ≠ v ∧ K.tail (K.reverse x.val) ≠ v :=
  (t.kept x.val).mp x.property

omit t in
theorem inside (x : S.Darts) (h : S.face x ≠ none) : K.next x.val = (S.next x).val :=
  (S.next_bounded x ((S.takes_iff_not_forward x).mpr (mt (S.face_none_iff x).mpr h))).symm

theorem out_outer (x : S.Darts) (h : K.tail (K.reverse (K.next x.val)) = v) :
    S.face x = none := by
  by_contra hn
  rw [inside x hn] at h
  exact (t.off _).2 h

theorem into (d : D) (h : K.tail (K.reverse d) = v) : S.keeps (K.next.symm d) := by
  have hh : K.tail (K.reverse (K.next.symm d)) = K.tail d := by
    rw [← K.facial_step,Equiv.apply_symm_apply]
  rw [t.kept,hh]
  refine ⟨fun he => t.turn d ?_, fun e => K.endpoints_ne d (e.trans h.symm)⟩
  have eq : K.reverse d = K.next.symm d :=
    K.unique_dart (Prod.ext (h.trans he.symm) ((congrArg K.tail (K.reverse_involutive d)).trans hh.symm))
  rw [eq,Equiv.apply_symm_apply]

theorem away (d : D) (h : K.tail (K.reverse d) = v) : S.keeps (K.next (K.reverse d)) := by
  have hh : K.tail (K.next (K.reverse d)) = K.tail d := by
    rw [K.facial_step,K.reverse_involutive]
  rw [t.kept,hh]
  exact ⟨fun e => K.endpoints_ne d (e.trans h.symm), fun e =>
    t.turn d (K.unique_dart (Prod.ext hh (e.trans h.symm)))⟩

omit t in
theorem land (hm : 3 ≤ m) (x : S.Darts) (d : D) (h : S.face x = none)
    (hd : S.keeps (K.next d)) (hh : K.tail (K.reverse d) = K.tail (K.reverse x.val))
    (ho : ∀ y : S.Darts, d = y.val → S.face y = none) :
    K.next d = (S.next x).val := by
  let z : S.Darts := ⟨K.next d,hd⟩
  have hz : S.face z = none := by
    obtain ⟨y,hy⟩ := S.next.surjective z
    rw [← hy,S.face_next]
    by_contra hn
    exact hn (ho y (K.next.injective ((congrArg Subtype.val hy).symm.trans (inside y hn).symm)))
  apply congrArg Subtype.val (show z = S.next x from ?_)
  apply (S.disk hm).face_simple
  · exact hz.trans ((S.face_next _).trans h).symm
  · apply Subtype.ext
    exact (K.facial_step _).trans (hh.trans (congrArg Subtype.val (S.facial_step x)).symm)

def expansion (hm : 3 ≤ m) (t : Deletes S v) : Expansion (frame K) (frame (S.disk hm)) where
  i := ⟨Subtype.val, Subtype.val_injective⟩
  gap x := K.tail (K.reverse (K.next x.val)) = v
  rev _ := rfl
  inv := K.reverse_involutive
  stay x h := by
    by_cases ho : S.face x = none
    · exact land hm x x.val ho ((t.kept _).mpr ⟨by rw [K.facial_step]; exact (t.off x).2,h⟩)
        rfl (fun y he => (Subtype.ext he : x = y) ▸ ho)
    · exact inside _ ho
  jump x h := by
    exact land hm x _ (t.out_outer _ h) (t.away _ h)
      (by change K.tail (K.reverse (K.reverse (K.next x.val))) = _; rw [K.reverse_involutive,K.facial_step]) (fun y he =>
        ((t.off y).1 (by rw [← he]; exact h)).elim)
  miss x h y he := (t.off y).2 (by rw [← show K.next x.val = y.val from he]; exact h)
  apart x h y g he := (t.off x).2 (by rw [← K.facial_step,
    show K.next x.val = K.reverse (K.next y.val) from he]; exact g)
  cover d := by
    by_cases ht : K.tail d = v
    · have he : K.tail (K.reverse (K.reverse d)) = v := by rwa [K.reverse_involutive]
      refine Or.inr ⟨⟨_,t.into _ he⟩,?_,Or.inr ?_⟩
      · change K.tail (K.reverse (K.next (K.next.symm _))) = _
        rwa [Equiv.apply_symm_apply]
      · change d = K.reverse (K.next (K.next.symm _))
        rw [Equiv.apply_symm_apply,K.reverse_involutive]
    by_cases hh : K.tail (K.reverse d) = v
    · refine Or.inr ⟨⟨_,t.into _ hh⟩,?_,Or.inl (K.next.apply_symm_apply _).symm⟩
      change K.tail (K.reverse (K.next (K.next.symm _))) = _
      rwa [Equiv.apply_symm_apply]
    · exact Or.inl ⟨⟨_,(t.kept d).mpr ⟨ht,hh⟩⟩,rfl⟩

variable (hm : 3 ≤ m)

theorem exit_iff (d : D) :
    (t.expansion hm).Exit d ↔ K.tail (K.reverse d) = v := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h
  · intro h
    refine ⟨⟨_,t.into d h⟩,?_,(K.next.apply_symm_apply _).symm⟩
    change K.tail (K.reverse (K.next (K.next.symm d))) = v
    rwa [Equiv.apply_symm_apply]

theorem entry_iff (d : D) : (t.expansion hm).Entry d ↔ K.tail d = v := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h
  · intro h
    obtain ⟨x,hx,he⟩ := (t.exit_iff hm (K.reverse d)).mpr (by rwa [K.reverse_involutive])
    exact ⟨x,hx,(K.reverse_involutive d).symm.trans (congrArg K.reverse he)⟩

theorem sites : (t.expansion hm).Sites K.face where
  same := K.face_next
  orbit := K.face_orbit
  pair d := by
    rw [t.exit_iff,t.entry_iff]
    exact (congrArg (· = v) (K.facial_step d)).symm.to_iff
  unique x y hx hy hf := K.face_simple _ _ hf (((t.entry_iff hm x).mp hx).trans
    ((t.entry_iff hm y).mp hy).symm)

end Deletes
end Pentagulation.Six.Cover
