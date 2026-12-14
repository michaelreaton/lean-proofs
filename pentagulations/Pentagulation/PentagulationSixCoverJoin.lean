import Pentagulation.PentagulationSixCoverExpose
import Pentagulation.PentagulationSixCoverLeaf

/-!
# Degrees and inherited ports at a cut

A port at the remote end of a two-port disk forces the other old port
to lie on the exposed piece. The degree of a shared endpoint is the sum
of its two partial degrees minus one.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {P : Finset D} {d e : D}

namespace Cut
variable (c : Cut a)

omit [DecidableEq D] in
theorem degree_sum (x : c.S.Verts) (y : c.T.Verts) (h : x.val = y.val) :
    c.L.degree x + c.R.degree y = K.degree x.val + 1 := by
  have he := (c.ends x.val).mp ⟨x.property, h.symm ▸ y.property⟩
  let A := univ.filter fun t => K.tail t = x.val ∧ c.S.keeps t
  let B := univ.filter fun t => K.tail t = x.val ∧ c.T.keeps t
  have hu : A ∪ B = univ.filter (fun t => K.tail t = x.val) := by
    ext t
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, ← and_or_left,
      c.darts t, and_true]
  have hi : (A ∩ B).card = 1 := by
    have iff (t : D) : t ∈ A ∩ B ↔ K.tail t = x.val ∧
        (t = a.chord ∨ t = K.reverse a.chord) := by
      simp only [A, B, mem_inter, mem_filter, mem_univ, true_and, ← c.common]
      tauto
    rw [card_eq_one]
    rcases he with he | he
    · refine ⟨a.chord, ?_⟩
      ext t
      rw [iff, he, mem_singleton]
      exact ⟨fun ⟨ht, ht'⟩ => ht'.resolve_right (fun e =>
        K.endpoints_ne _ (ht.symm.trans (congrArg K.tail e))), fun e => ⟨congrArg _ e, Or.inl e⟩⟩
    · refine ⟨K.reverse a.chord, ?_⟩
      ext t
      rw [iff, he, mem_singleton]
      exact ⟨fun ⟨ht, ht'⟩ => ht'.resolve_left (fun e =>
        K.endpoints_ne _ ((congrArg K.tail e.symm).trans ht)), fun e => ⟨congrArg _ e, Or.inr e⟩⟩
  unfold L R
  rw [Port.degree_filter, Port.degree_filter, ← h]
  change A.card + B.card = _
  rw [← card_union_add_card_inter, hu, hi]
  rfl

omit [DecidableEq D] in
theorem at_tail :
    c.L.degree (c.L.tail c.left.dart) + c.R.degree (c.R.tail (c.R.reverse c.right.dart)) =
      K.degree (K.tail a.chord) + 1 := by
  have e : (c.L.tail c.left.dart).val = K.tail a.chord := congrArg K.tail c.lval
  rw [← e]
  apply c.degree_sum
  change K.tail c.left.dart.val = K.tail (K.reverse c.right.dart.val)
  rw [c.lval,c.rval,K.reverse_involutive]

omit [DecidableEq D] in
theorem at_head :
    c.L.degree (c.L.tail (c.L.reverse c.left.dart)) + c.R.degree (c.R.tail c.right.dart) =
      K.degree (K.tail (K.reverse a.chord)) + 1 := by
  have e : (c.L.tail (c.L.reverse c.left.dart)).val = K.tail (K.reverse a.chord) :=
    congrArg (K.tail ∘ K.reverse) c.lval
  rw [← e]
  apply c.degree_sum
  change K.tail (K.reverse c.left.dart.val) = K.tail c.right.dart.val
  rw [c.lval,c.rval]

omit [DecidableEq V] [DecidableEq D] in
theorem left_rim (x : c.S.Verts) (h : c.L.OnBoundary x) : K.OnBoundary x.val := by
  obtain ⟨t, rfl, ht⟩ := h
  by_cases e : t = c.left.dart
  · subst t
    change K.OnBoundary (K.tail c.left.dart.val)
    rw [c.lval]
    exact a.isChord.1
  · exact ⟨t.val,rfl,c.left.rest t ht e⟩

omit [DecidableEq V] [DecidableEq D] in
theorem right_rim (x : c.T.Verts) (h : c.R.OnBoundary x) : K.OnBoundary x.val := by
  obtain ⟨t, rfl, ht⟩ := h
  by_cases e : t = c.right.dart
  · subst t
    change K.OnBoundary (K.tail c.right.dart.val)
    rw [c.rval]
    exact a.isChord.2.1
  · exact ⟨t.val,rfl,c.right.rest t ht e⟩

omit [DecidableEq V] [DecidableEq D] in
theorem only_left (hd : K.face d = none) (h : c.S.keeps d) : ¬ c.T.keeps d := by
  intro he
  rcases (c.common d).mp ⟨h,he⟩ with rfl | rfl
  · exact a.isChord.2.2.1 hd
  · exact a.isChord.2.2.2 hd

omit [DecidableEq V] in
theorem leaf_mark (h : ¬ c.S.keeps d) : c.left.marks {d} = {c.left.dart} := by
  ext x
  rw [Port.mem_marks, mem_singleton, mem_singleton]
  exact or_iff_left (fun e => h (e ▸ x.property))

omit [DecidableEq V] in
theorem right_mark (y : c.T.Darts) : c.right.marks {y.val} = {c.right.dart,y} := by
  ext x
  rw [Port.mem_marks, mem_singleton, mem_insert, mem_singleton, Subtype.val_inj]

end Cut

theorem expose_pair (t : Marked K {d,e})
    (hj : K.interiorVertices.card ≤ 2) (ch : ¬ Chordless K) :
    ∃ (a : K.ChordArc) (c : Cut a) (x : c.S.Darts) (y : c.T.Darts),
      Chordless c.L ∧ x.val = d ∧ y.val = e ∧
      x ≠ c.left.dart ∧ y ≠ c.right.dart ∧
      Marked c.L {x,c.left.dart} ∧ Marked c.R {c.right.dart,y} := by
  have he := t.rim e (by simp)
  have hd := t.rim d (by simp)
  obtain ⟨a,c,hc,hn⟩ := ChordArc.expose ch e he
  have hl : c.S.keeps d := by
    by_contra h
    have hm : c.left.marks {d,e} = {c.left.dart} := by
      ext x
      rw [Port.mem_marks, mem_insert, mem_singleton, mem_singleton]
      exact or_iff_left (fun f => f.elim (fun f => h (f ▸ x.property)) (fun f => hn (f ▸ x.property)))
    have h6 := (c.marked_left t).six (by rw [hm, card_singleton])
    have := c.interiors
    omega
  have hr := (c.darts e).resolve_left hn
  have hn' := c.only_left hd hl
  let x : c.S.Darts := ⟨d,hl⟩
  let y : c.T.Darts := ⟨e,hr⟩
  have hx : x ≠ c.left.dart := fun f =>
    a.isChord.2.2.1 ((congrArg K.face ((congrArg Subtype.val f).trans c.lval)).symm.trans hd)
  have hy : y ≠ c.right.dart := fun f =>
    a.isChord.2.2.2 ((congrArg K.face ((congrArg Subtype.val f).trans c.rval)).symm.trans he)
  refine ⟨a,c,x,y,hc,rfl,rfl,hx,hy,?_,?_⟩
  · have hm : c.left.marks {d,e} = {x,c.left.dart} := by
      ext z
      rw [Port.mem_marks, mem_insert, mem_singleton, mem_insert, mem_singleton]
      have h : z.val ≠ e := fun f => hn (f ▸ z.property)
      have h' : z.val = d ↔ z = x := ⟨fun f => Subtype.ext f, fun f => congrArg Subtype.val f⟩
      tauto
    rw [← hm]
    exact c.marked_left t
  · have hm : c.right.marks {d,e} = {c.right.dart,y} := by
      ext z
      rw [Port.mem_marks, mem_insert, mem_singleton, mem_insert, mem_singleton]
      have h : z.val ≠ d := fun f => hn' (f ▸ z.property)
      have h' : z.val = e ↔ z = y := ⟨fun f => Subtype.ext f, fun f => congrArg Subtype.val f⟩
      tauto
    rw [← hm]
    exact c.marked_right t

end Pentagulation.Six.Cover
