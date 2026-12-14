import Pentagulation.PentagulationSixCoverExpand
import Pentagulation.PentagulationLowerOpenedDisk

/-!
# Completing the opened dual disk recovers the map

At a retained dart the next dart of the primal rotation either stays or
leaves the disk. In the latter case the edge is a marked edge and the
next dart around the same pentagon is retained. The missing dart is
detected intrinsically by degree four at the end of an outer dart.
-/
namespace Pentagulation.Six.Cover

open LowerBridge
open scoped Classical

namespace Fan

variable {n p v : ℕ} (M : SphereMap n p v) (hc : ThreeConnected M.graph) (hn : 3 ≤ n)

def full : Frame (Dart n p) := ⟨M.reverse, rotation M⟩

theorem face_step (d : Dart n p) : dartFace (rotation M d) = dartFace (M.reverse d) :=
  dartFace_faceNext _

include M in
theorem move (d : Dart n p) : faceNext n p d ≠ d := by
  intro h
  exact M.endpoints_ne d (by rw [← M.facial_step, h])

include hc hn in
theorem before {z : Dart n p} (hz : dartFace (M.reverse z) = none) :
    ∃ x : (M.openedSide hc hn).Darts, rotation M x.val = z := by
  obtain ⟨d, rfl⟩ := (rotation M).surjective z
  have hr : dartFace (M.reverse d) ≠ none := by
    rw [← face_step M d, ← hz]
    exact (M.dartFace_reverse_ne hn _).symm
  have hd : dartFace d ≠ none := by
    intro h
    have eq : M.reverse d = rotation M d := M.dual_dart_injective hc hn (Prod.ext
      (face_step M d).symm (by
        change dartFace (M.reverse (M.reverse d)) = dartFace (M.reverse (rotation M d))
        rw [M.reverse_involutive, h, hz]))
    exact move M _ eq.symm
  exact ⟨⟨d, (M.openedSide_keeps_iff hc hn _).mpr ⟨hd, hr⟩⟩, rfl⟩

include hc hn in
theorem after {z : Dart n p} (hz : dartFace (M.reverse z) = none) :
    (M.openedSide hc hn).keeps (faceNext n p z) := by
  rw [M.openedSide_keeps_iff, dartFace_faceNext]
  refine ⟨fun h => M.dartFace_reverse_ne hn z (hz.trans h.symm), fun h => move M z ?_⟩
  exact M.dual_dart_injective hc hn (Prod.ext (dartFace_faceNext z) (h.trans hz.symm))

theorem first_hit (x : (M.openedSide hc hn).Darts) :
    ∃ m > 0, ((faceNext n p)^[m]) (M.reverse x.val) = ((M.openedSide hc hn).next x).val ∧
      ∀ j, 0 < j → j < m → ¬ (M.openedSide hc hn).keeps
        (((faceNext n p)^[j]) (M.reverse x.val)) := by
  let S := M.openedSide hc hn
  have hit := S.rot_first_hit (S.reverse x)
  have hr : S.reverse (S.reverse x) = x := Subtype.ext (M.reverse_involutive _)
  rw [hr] at hit
  have hrot : Disk.Fence.Side.rot (K := M.dualDisk hc hn (M.openedOuter hn)) = faceNext n p := by
    funext d
    change faceNext n p (M.reverse (M.reverse d)) = _
    rw [M.reverse_involutive]
  simp only [hrot] at hit
  exact hit

def gap (x : (M.openedSide hc hn).Darts) : Prop :=
  dartFace (M.reverse (rotation M x.val)) = none

theorem skip (x : (M.openedSide hc hn).Darts) (h : gap M hc hn x) :
    ¬(M.openedSide hc hn).keeps (rotation M x.val) :=
  fun k => ((M.openedSide_keeps_iff hc hn _).mp k).2 h

theorem stay (x : (M.openedSide hc hn).Darts) (h : ¬ gap M hc hn x) :
    rotation M x.val = ((M.openedSide hc hn).next x).val := by
  obtain ⟨m, hm, he, hfirst⟩ := first_hit M hc hn x
  have hk : (M.openedSide hc hn).keeps (rotation M x.val) :=
    (M.openedSide_keeps_iff hc hn _).mpr
      ⟨by rw [face_step]; exact ((M.openedSide_keeps_iff hc hn _).mp x.property).2, h⟩
  have hl : m ≤ 1 := le_of_not_gt (fun hh => hfirst 1 (by decide) hh hk)
  rw [show m = 1 by omega] at he
  exact he

theorem jump (x : (M.openedSide hc hn).Darts) (h : gap M hc hn x) :
    rotation M (M.reverse (rotation M x.val)) = ((M.openedSide hc hn).next x).val := by
  obtain ⟨m, hm, he, hfirst⟩ := first_hit M hc hn x
  have h₁ : m ≠ 1 := by
    rintro rfl
    change rotation M x.val = _ at he
    exact skip M hc hn x h (by rw [he]; exact ((M.openedSide hc hn).next x).property)
  have h₂ : m ≤ 2 :=
    le_of_not_gt (fun hh => hfirst 2 (by decide) hh (after M hc hn h))
  rw [show m = 2 by omega] at he
  rw [rotation_apply, M.reverse_involutive]
  exact he

noncomputable def expansion :
    Expansion (full M) (frame (M.openedDisk hc hn)) where
  i := ⟨Subtype.val, Subtype.val_injective⟩
  gap := gap M hc hn
  rev _ := rfl
  inv := M.reverse_involutive
  stay := stay M hc hn
  jump := jump M hc hn
  miss x hx y he := skip M hc hn x hx (by
    change rotation M x.val = y.val at he
    rw [he]; exact y.property)
  apart x _ y hy he := by
    have hd := ((M.openedSide_keeps_iff hc hn _).mp x.property).2
    apply hd
    rw [← face_step M x.val]
    exact (congrArg dartFace he).trans hy
  cover d := by
    by_cases hd : (M.openedSide hc hn).keeps d
    · exact Or.inl ⟨⟨d, hd⟩, rfl⟩
    rw [M.openedSide_keeps_iff] at hd
    right
    by_cases h : dartFace (M.reverse d) = none
    · obtain ⟨x, hx⟩ := before M hc hn h
      exact ⟨x, by unfold gap; rwa [hx], Or.inl hx.symm⟩
    · have hr : dartFace (M.reverse (M.reverse d)) = none := by
        rw [M.reverse_involutive]; exact Classical.byContradiction (fun hn => hd ⟨hn,h⟩)
      obtain ⟨x, hx⟩ := before M hc hn hr
      exact ⟨x, by unfold gap; rwa [hx], Or.inr (by
        change d = M.reverse (rotation M x.val)
        rw [hx, M.reverse_involutive])⟩

theorem exit_iff (d : Dart n p) :
    (expansion M hc hn).Exit d ↔ dartFace (M.reverse d) = none := by
  constructor
  · rintro ⟨x, h, rfl⟩
    exact h
  · intro h
    obtain ⟨x, hx⟩ := before M hc hn h
    exact ⟨x, by change gap M hc hn x; unfold gap; rwa [hx], hx.symm⟩

theorem entry_iff (d : Dart n p) :
    (expansion M hc hn).Entry d ↔ dartFace d = none := by
  constructor
  · rintro ⟨x, h, rfl⟩
    exact h
  · intro h
    obtain ⟨x, hx, he⟩ := (exit_iff M hc hn (M.reverse d)).mpr (by rw [M.reverse_involutive, h])
    exact ⟨x, hx, (M.reverse_involutive d).symm.trans (congrArg M.reverse he)⟩

theorem sites : (expansion M hc hn).Sites M.tail where
  same := tail_rotation M
  orbit := M.vertex_orbit
  pair d := by
    rw [exit_iff, entry_iff]
    exact (congrArg (· = none) (face_step M d).symm).to_iff
  unique d t hd ht h := M.eq_of_face_tail
    (((entry_iff M hc hn d).mp hd).trans ((entry_iff M hc hn t).mp ht).symm) h


theorem outer (x : (M.openedSide hc hn).Darts) (h : gap M hc hn x) :
    (M.openedDisk hc hn).face x = none := by
  apply (Disk.Fence.Side.face_none_iff _ _).mpr
  exact Classical.byContradiction (fun he =>
    skip M hc hn x h (by
      have hh := (M.openedSide hc hn).next_bounded x
        (((M.openedSide hc hn).takes_iff_not_forward x).mpr he)
      change _ = rotation M x.val at hh
      rw [← hh]
      exact ((M.openedSide hc hn).next x).property))

theorem four_iff (x : (M.openedSide hc hn).Verts) :
    (M.openedDisk hc hn).degree x = 4 ↔
    ∃ z, dartFace z = x.val ∧ dartFace (M.reverse z) = none := by
  obtain ⟨f, hf⟩ := M.openedSide_vert_some hc hn x
  rw [M.openedDisk_degree hc hn x f hf, hf]
  have hd := M.card_deletedPositions hc hn f
  constructor
  · intro h
    have hp : 0 < (M.deletedPositions f).card := by rw [hd]; split_ifs at * <;> omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    exact ⟨Sum.inr (f, j), rfl, by simpa [SphereMap.deletedPositions] using hj⟩
  · rintro ⟨i | ⟨g, j⟩, he, hz⟩
    · contradiction
    · have eg : g = f := Option.some.inj he
      subst g
      have hp : 0 < (M.deletedPositions f).card := Finset.card_pos.mpr
        ⟨j, by simpa [SphereMap.deletedPositions] using hz⟩
      rw [hd] at hp
      split_ifs at * <;> omega

theorem gap_iff (x : (M.openedSide hc hn).Darts) :
    (expansion M hc hn).gap x ↔ (M.openedDisk hc hn).face x = none ∧
      (M.openedDisk hc hn).degree ((M.openedDisk hc hn).tail ((M.openedDisk hc hn).reverse x)) = 4 := by
  rw [four_iff]
  constructor
  · intro h
    exact ⟨outer M hc hn x h, rotation M x.val, face_step M x.val, h⟩
  · rintro ⟨ho, z, hz, h⟩
    obtain ⟨y, rfl⟩ := before M hc hn h
    have oy := outer M hc hn y h
    let K := M.openedDisk hc hn
    have eq : K.tail (K.reverse y) = K.tail (K.reverse x) :=
      Subtype.ext ((face_step M _).symm.trans hz)
    have ey : y = x := K.next.injective (K.face_simple _ _
      (((K.face_next _).trans oy).trans ((K.face_next _).trans ho).symm)
      (((K.facial_step _).trans eq).trans (K.facial_step _).symm))
    subst y
    exact h

end Fan
end Pentagulation.Six.Cover
