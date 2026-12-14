import Pentagulation.PentagulationSixCoverJoin

/-!
# Endpoint bookkeeping for a chain

False denotes the tail and true the head of an outer dart. The two copies
of a cut edge therefore use opposite indices at the same vertex.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {a : K.ChordArc} {P : Finset D} {d e : D}

def tip (K : Disk V D F) (d : D) (b : Bool) : V :=
  if b then K.tail (K.reverse d) else K.tail d

theorem tip_ne (K : Disk V D F) (d : D) (b : Bool) : tip K d b ≠ tip K d (!b) := by
  cases b
  · exact K.endpoints_ne d
  · exact (K.endpoints_ne d).symm

theorem tip_end (K : Disk V D F) (d : D) (b : Bool) : EndAt K d (tip K d b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem end_iff {x : V} : EndAt K d x ↔ ∃ b, x = tip K d b :=
  ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),
    by rintro ⟨b, rfl⟩; exact tip_end _ _ _⟩

theorem tip_outer (hd : K.face d = none) (b : Bool) : K.OnBoundary (tip K d b) := by
  cases b
  · exact ⟨_,rfl,hd⟩
  · exact ⟨K.next d,K.facial_step _,(K.face_next _).trans hd⟩

theorem same_tip (hd : K.face d = none) (he : K.face e = none) (hne : d ≠ e)
    (b : Bool) : tip K d b ≠ tip K e b := by
  cases b
  · exact fun h => hne (K.face_simple _ _ (hd.trans he.symm) h)
  · exact fun h => hne (K.next.injective (K.face_simple _ _
      (((K.face_next _).trans hd).trans ((K.face_next _).trans he).symm)
      (((K.facial_step _).trans h).trans (K.facial_step _).symm)))

def Apart (K : Disk V D F) (d e : D) := ∀ i j, tip K d i ≠ tip K e j

theorem Apart.symm (h : Apart K d e) : Apart K e d := fun i j => (h j i).symm

theorem Apart.off (h : Apart K d e) (i : Bool) : ¬EndAt K e (tip K d i) :=
  fun g => (end_iff.mp g).elim fun j hj => h i j hj

variable [DecidableEq V] [DecidableEq D] [DecidableEq F]

def valence (K : Disk V D F) (d : D) (i : Bool) := K.degree (tip K d i)

omit [DecidableEq D] in
theorem Marked.min (h : Marked K P) {x : V} (hx : K.OnBoundary x) : 2 ≤ K.degree x := by
  obtain ⟨d, rfl, hd⟩ := hx
  obtain ⟨a, rfl⟩ := K.next.surjective d
  have ha := (K.face_next a).symm.trans hd
  have hn : K.tail a ≠ K.tail (K.next (K.next a)) := by
    intro he
    have hl := h.len
    have eq := K.boundary_tail_inj a ha (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) he
    exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val eq)
  rw [← nbr_card]
  exact one_lt_card.mpr ⟨_, nbr_symm.mpr (mem_nbr.mpr ⟨a,rfl,(K.facial_step _).symm⟩),
    _,mem_nbr.mpr ⟨K.next a,rfl,(K.facial_step _).symm⟩,hn⟩

omit [DecidableEq F] in
theorem apart_of_four (h : (ends K {d,e}).card = 4) :
    Apart K d e := by
  intro i j he
  have hs : ends K {d,e} ⊆ {tip K d i, tip K d (!i), tip K e (!j)} := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := mem_ends.mp hx
    obtain ⟨b, rfl⟩ := end_iff.mp hx
    rw [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · by_cases hb : b = i
      · simp [hb]
      · have hb' : b = !i := by cases b <;> cases i <;> simp_all
        simp [hb']
    · by_cases hb : b = j
      · simp [hb,he]
      · have hb' : b = !j := by cases b <;> cases j <;> simp_all
        simp [hb']
  have := (card_le_card hs).trans card_le_three
  omega

theorem Marked.touch (t : Marked K {d,e}) (hne : d ≠ e) (hb : K.boundaryLength = 3) :
    ∃ i, tip K d i = tip K e (!i) ∧ ¬EndAt K e (tip K d (!i)) ∧
      ¬EndAt K d (tip K e i) := by
  have hd := t.rim d (by simp)
  have he := t.rim e (by simp)
  have one (d e : D) (hd : K.face d = none) (he : K.face e = none)
      (h : K.next d = e) : tip K d true = tip K e false ∧
      ¬EndAt K e (tip K d false) ∧ ¬EndAt K d (tip K e true) := by
    subst e
    have h₁ := K.endpoints_ne d
    have h₂ := K.endpoints_ne (K.next d)
    have h₃ : K.tail d ≠ K.tail (K.next (K.next d)) := by
      intro h
      have eq := K.boundary_tail_inj d hd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
      exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val eq)
    rw [K.facial_step] at h₃
    exact ⟨(K.facial_step _).symm, fun g => g.elim (fun f => h₁ (f.trans (K.facial_step _))) h₃,
      fun g => g.elim h₃.symm (fun f => h₂ ((K.facial_step _).trans f.symm))⟩
  obtain ⟨j,hj⟩ := (K.boundaryDarts d hd).surjective ⟨e,(K.mem_faceDarts ..).mpr he⟩
  have h : (K.next^[j.val]) d = e :=
    (K.boundaryDarts_apply _ _ _).symm.trans (congrArg Subtype.val hj)
  have hj' := j.isLt
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with hj | hj | hj
  · rw [hj] at h; exact (hne h).elim
  · rw [hj] at h
    exact ⟨true,one d e hd he h⟩
  · have h' : K.next e = d := by
      rw [← h, ← Function.iterate_succ_apply' K.next j.val d, show j.val.succ = K.boundaryLength by omega,
        K.boundary_period _ hd]
    obtain ⟨x,y,z⟩ := one e d he hd h'
    exact ⟨false,x.symm,z,y⟩

namespace Cut
variable (c : Cut a)
omit [DecidableEq V] [DecidableEq D] in
theorem left_tip (x : c.S.Darts) (i : Bool) : (tip c.L x i).val = tip K x.val i := by
  cases i <;> rfl

omit [DecidableEq V] [DecidableEq D] in
theorem right_tip (x : c.T.Darts) (i : Bool) : (tip c.R x i).val = tip K x.val i := by
  cases i <;> rfl

omit [DecidableEq V] [DecidableEq D] in
theorem left_seam (i : Bool) : (tip c.L c.left.dart i).val = tip K a.chord i := by
  rw [c.left_tip,c.lval]

omit [DecidableEq V] [DecidableEq D] in
theorem right_seam (i : Bool) : (tip c.R c.right.dart (!i)).val = tip K a.chord i := by
  rw [c.right_tip,c.rval]
  cases i <;> simp [tip,K.reverse_involutive a.chord]

omit [DecidableEq D] in
theorem join (i : Bool) :
    valence c.L c.left.dart i + valence c.R c.right.dart (!i) =
      K.degree (tip K a.chord i) + 1 := by
  cases i
  · exact c.at_tail
  · exact c.at_head

omit [DecidableEq D] in
theorem left_free (x : c.S.Darts) (i : Bool) (h : ¬EndAt c.L c.left.dart (tip c.L x i)) :
    valence K x.val i = valence c.L x i := by
  unfold valence
  rw [← c.left_tip]
  symm
  apply c.left.degree_full _ c.full_left
  intro he
  exact h (he.imp Subtype.ext Subtype.ext)

omit [DecidableEq D] in
theorem right_free (y : c.T.Darts) (i : Bool) (h : ¬EndAt c.R c.right.dart (tip c.R y i)) :
    valence K y.val i = valence c.R y i := by
  unfold valence
  rw [← c.right_tip]
  symm
  apply c.right.degree_full _ c.full_right
  intro he
  exact h (he.imp Subtype.ext Subtype.ext)

end Cut

/-- All rim degrees have a specified upper bound. A port still has to
gain at least one edge at each end when closed. -/
structure Room (K : Disk V D F) (P : Finset D) (m : ℕ) : Prop where
  rim : ∀ x, K.OnBoundary x → K.degree x ≤ m
  port : ∀ d ∈ P, ∀ i, valence K d i < m

namespace Cut
variable (c : Cut a) {m : ℕ}

theorem left_room (t : Marked K P) (r : Room K P m) : Room c.L (c.left.marks P) m := by
  have seam (i : Bool) : valence c.L c.left.dart i < m := by
    have h := (c.marked_right t).min (tip_outer (K := c.R) (d := c.right.dart)
      c.right.outer (!i))
    change 2 ≤ valence c.R c.right.dart (!i) at h
    have hb : K.OnBoundary (tip K a.chord i) := by
      cases i
      · exact a.isChord.1
      · exact a.isChord.2.1
    have := r.rim _ hb
    have := c.join i
    omega
  constructor
  · intro x hx
    by_cases he : EndAt c.L c.left.dart x
    · obtain ⟨i, rfl⟩ := end_iff.mp he
      exact (seam i).le
    · unfold L
      rw [c.left.degree_full _ c.full_left x (fun g => he (g.imp Subtype.ext Subtype.ext))]
      exact r.rim _ (c.left_rim x hx)
  · intro x hx i
    by_cases he : EndAt c.L c.left.dart (tip c.L x i)
    · obtain ⟨j,hj⟩ := end_iff.mp he
      unfold valence; rw [hj]; exact seam j
    · have hx' := (c.left.mem_marks P x).mp hx
      have hn : x ≠ c.left.dart := by rintro rfl; exact he (tip_end ..)
      rw [← c.left_free x i he]
      exact r.port _ (hx'.resolve_left hn) i

theorem right_room (t : Marked K P) (r : Room K P m) : Room c.R (c.right.marks P) m := by
  have seam (i : Bool) : valence c.R c.right.dart i < m := by
    have h := (c.marked_left t).min (tip_outer (K := c.L) (d := c.left.dart)
      c.left.outer (!i))
    change 2 ≤ valence c.L c.left.dart (!i) at h
    have hb : K.OnBoundary (tip K a.chord (!i)) := by
      cases i
      · exact a.isChord.2.1
      · exact a.isChord.1
    have := r.rim _ hb
    have hj := c.join (!i)
    rw [Bool.not_not] at hj
    omega
  constructor
  · intro x hx
    by_cases he : EndAt c.R c.right.dart x
    · obtain ⟨i, rfl⟩ := end_iff.mp he
      exact (seam i).le
    · unfold R
      rw [c.right.degree_full _ c.full_right x (fun g => he (g.imp Subtype.ext Subtype.ext))]
      exact r.rim _ (c.right_rim x hx)
  · intro x hx i
    by_cases he : EndAt c.R c.right.dart (tip c.R x i)
    · obtain ⟨j,hj⟩ := end_iff.mp he
      unfold valence; rw [hj]; exact seam j
    · have hx' := (c.right.mem_marks P x).mp hx
      have hn : x ≠ c.right.dart := by rintro rfl; exact he (tip_end ..)
      rw [← c.right_free x i he]
      exact r.port _ (hx'.resolve_left hn) i

end Cut
end Pentagulation.Six.Cover
