import Pentagulation.PentagulationSixCoverSew
import Pentagulation.PentagulationLowerCutPath
import Pentagulation.PentagulationLowerLeafGeometry

/-!
# Realizing the sewing data on a chord cut

The only local face steps changed on reassembly are those at the two
copies of the chord. Simplicity of the ambient outer face determines both
new steps, without any choice of cyclic indices on the two disks.
-/

namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {m k : ℕ} {C : K.Fence m} {E : K.Fence k}

/-- The port is the only new dart of the outer orbit of the piece. -/
structure Port (S : C.Side) where
  dart : S.Darts
  outer : S.face dart = none
  rest : ∀ d : S.Darts, S.face d = none → d ≠ dart → K.face d.val = none

namespace Port
variable {S : C.Side} {T : E.Side}

def piece (P : Port S) (hm : 3 ≤ m) : Piece (frame K) (frame (S.disk hm)) where
  port := P.dart
  incl := ⟨Subtype.val, Subtype.val_injective⟩
  rev _ := rfl
  stay d hd he := by
    change K.next d.val = (S.next d).val
    by_cases h : S.face d = none
    · exact K.face_simple _ _ (((K.face_next _).trans (P.rest d h hd)).trans
        (P.rest (S.next d) ((S.face_next d).trans h) he).symm)
        ((K.facial_step _).trans (congrArg Subtype.val (S.facial_step d)).symm)
    · exact (S.next_bounded d ((S.takes_iff_not_forward d).mpr
        (mt (S.face_none_iff d).mpr h))).symm

theorem next_ne (d : S.Darts) : S.next d ≠ d := by
  intro h
  have e : K.tail (S.next d).val = K.tail (K.reverse d.val) :=
    congrArg Subtype.val (S.facial_step d)
  rw [h] at e
  exact K.endpoints_ne _ e

theorem turn (P : Port S) (Q : Port T) (h : P.dart.val = K.reverse Q.dart.val) :
    K.next (S.next.symm P.dart).val = (T.next Q.dart).val := by
  have hp := P.rest (S.next.symm P.dart)
    (by rw [← S.face_next, Equiv.apply_symm_apply, P.outer])
    (fun he => next_ne P.dart (by rw [← he, Equiv.apply_symm_apply, he]))
  have hq := Q.rest _ ((T.face_next _).trans Q.outer) (next_ne _)
  apply K.face_simple
  · exact ((K.face_next _).trans hp).trans hq.symm
  · have e : K.tail (S.next (S.next.symm P.dart)).val =
        K.tail (K.reverse (S.next.symm P.dart).val) :=
      congrArg Subtype.val (S.facial_step _)
    rw [Equiv.apply_symm_apply, h] at e
    exact ((K.facial_step _).trans e.symm).trans (congrArg Subtype.val (T.facial_step _)).symm

def sew (P : Port S) (Q : Port T) (hm : 3 ≤ m) (hk : 3 ≤ k)
    (h : P.dart.val = K.reverse Q.dart.val)
    (hc : ∀ d, S.keeps d ∨ T.keeps d)
    (ho : ∀ d, S.keeps d → T.keeps d → d = P.dart.val ∨ d = Q.dart.val) :
    Sew (frame K) (frame (S.disk hm)) (frame (T.disk hk)) where
  left := P.piece hm
  right := Q.piece hk
  seam := h
  back := by change Q.dart.val = K.reverse P.dart.val; rw [h, K.reverse_involutive]
  overlap x y he := by
    change x.val = y.val at he
    exact (ho _ x.property (he.symm ▸ y.property)).imp (fun e => Subtype.ext e)
      (fun e => Subtype.ext (he.symm.trans e))
  cover d := (hc d).imp (fun hd => ⟨⟨d, hd⟩, rfl⟩) (fun hd => ⟨⟨d, hd⟩, rfl⟩)
  lr := P.turn Q h
  rl := Q.turn P (by rw [h, K.reverse_involutive])
  ne e := K.endpoints_ne _ (congrArg K.tail (congrArg Subtype.val e).symm)

end Port

/-- A chord cut with its boundary marks, dart cover and vertex cover.
The vertex overlap is recorded for counting interiors in recursive cuts. -/
structure Cut [DecidableEq F] (a : K.ChordArc) where
  C : K.Fence (a.span + 1)
  E : K.Fence (K.boundaryLength - a.span + 1)
  S : C.Side
  T : E.Side
  left : Port S
  right : Port T
  lval : left.dart.val = a.chord
  rval : right.dart.val = K.reverse a.chord
  outer : ¬ S.takes none ∧ ¬ T.takes none
  faces : ∀ f : F, S.takes (some f) ↔ ¬ T.takes (some f)
  darts : ∀ d, S.keeps d ∨ T.keeps d
  common : ∀ d, (S.keeps d ∧ T.keeps d) ↔ d = a.chord ∨ d = K.reverse a.chord
  vertices : ∀ v, S.keepsVertex v ∨ T.keepsVertex v
  ends : ∀ v, (S.keepsVertex v ∧ T.keepsVertex v) ↔
    v = K.tail a.chord ∨ v = K.tail (K.reverse a.chord)

namespace Cut
variable [DecidableEq F] {a : K.ChordArc}

def sew (c : Cut a) :
    Sew (frame K) (frame (c.S.disk (by have := a.span_ge_two; omega)))
      (frame (c.T.disk (by have := a.span_succ_lt; omega))) :=
  c.left.sew c.right _ _ (by rw [c.lval, c.rval, K.reverse_involutive]) c.darts
    (fun d h g => by rw [c.lval, c.rval]; exact (c.common d).mp ⟨h,g⟩)

theorem exists_ordered (a : K.ChordArc) : ∃ c : Cut a, c.C = a.fence := by
  obtain ⟨C, E, S, T, ho, hf, hd, hb, hv, hw, cl, cr, el, er⟩ :=
    a.interiorPath.exists_disks (by decide) a.outer a.span_lt
  let l := Fin.last a.span
  let r := Fin.last (K.boundaryLength - a.span)
  have hl : C.dart l = a.chord := cr l (le_refl _)
  have hr : E.dart r = K.reverse a.chord := er r (le_refl _)
  let P : Port S := {
    dart := S.fenceDart l
    outer := (S.face_none_iff _).mpr ⟨l, rfl⟩
    rest := by
      intro d h hn
      obtain ⟨i, hi⟩ := (S.face_none_iff d).mp h
      have hlt : i.val < a.span := by
        by_contra! he
        exact hn (Subtype.ext (hi.symm.trans (cr i he |>.trans hl.symm)))
      rw [← hi, cl _ hlt, K.face_iterate, a.outer] }
  let Q : Port T := {
    dart := T.fenceDart r
    outer := (T.face_none_iff _).mpr ⟨r, rfl⟩
    rest := by
      intro d h hn
      obtain ⟨i, hi⟩ := (T.face_none_iff d).mp h
      have hlt : i.val < K.boundaryLength - a.span := by
        by_contra! he
        exact hn (Subtype.ext (hi.symm.trans (er i he |>.trans hr.symm)))
      rw [← hi, el _ hlt, K.face_iterate, a.outer] }
  have uses (d : D) : a.interiorPath.toDirectedPath.UsesEdge d ↔
      d = a.chord ∨ d = K.reverse a.chord := by
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl hi.symm
      · right
        change a.chord = K.reverse d at hi
        rw [hi, K.reverse_involutive]
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, (K.reverse_involutive _).symm⟩
  have eq : C = a.fence := by
    have eq' : C.dart = a.fence.dart := by
      funext i
      change C.dart i = a.arcDart i
      by_cases hi : i.val < a.span
      · rw [cl i hi, a.arcDart_before i hi]
      · rw [ChordArc.arcDart, ite_eq_right hi]
        exact cr i (le_of_not_gt hi)
    cases C
    cases h : a.fence
    rw [h] at eq'
    simp only at eq'
    subst_vars
    rfl
  refine ⟨⟨C, E, S, T, P, Q, hl, hr, ho, hf, hd, fun d => (hb d).trans (uses d), hv, ?_⟩, eq⟩
  intro x
  rw [hw]
  constructor
  · rintro ⟨d, hu, rfl⟩
    rcases (uses d).mp hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, (uses _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, (uses _).mpr (Or.inr rfl), rfl⟩

theorem exists_cut (a : K.ChordArc) : Nonempty (Cut a) :=
  (exists_ordered a).elim fun c _ => ⟨c⟩

end Cut
end Pentagulation.Six.Cover
