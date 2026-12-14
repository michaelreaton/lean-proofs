import Pentagulation.PentagulationSixCoverCut
import Pentagulation.PentagulationSixChord

/-!
# Ports and interior counts under arbitrary chord cuts

Each port is an outer dart. A cut distributes the old ports, adds one
new port on each side and partitions the interiors. Every low degree in a
subdisk is explained by a port there. These facts allow induction on the
rim length without a separate planar chord graph.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {m : ℕ} {C : K.Fence m} {S : C.Side}

def EndAt (K : Disk V D F) (d : D) (u : V) :=
  u = K.tail d ∨ u = K.tail (K.reverse d)

structure Marked [DecidableEq V] [DecidableEq F] (K : Disk V D F) (P : Finset D) : Prop where
  reg : K.Regular
  prop : K.Proper
  len : 3 ≤ K.boundaryLength
  rim : ∀ d ∈ P, K.face d = none
  low : ∀ u, K.degree u ≤ 3 → ∃ d ∈ P, EndAt K d u

namespace Port

variable (p : Port S)

/-- Nonend vertices retain their full stars. -/
def Full : Prop := ∀ x : S.Verts, ¬ EndAt K p.dart.val x.val →
  ∀ d, K.tail d = x.val → S.keeps d

variable [DecidableEq V] [DecidableEq D] [DecidableEq F]

omit [DecidableEq V] [DecidableEq D] in
theorem length (hm : 3 ≤ m) : (S.disk hm).boundaryLength = m := by
  let e : Fin m ≃ ↥((S.disk hm).faceDarts none) := Equiv.ofBijective
    (fun j => ⟨S.fenceDart j, (Disk.mem_faceDarts ..).mpr
      ((S.face_none_iff _).mpr ⟨j, rfl⟩)⟩) (by
        constructor
        · intro i j he
          exact C.dart_injective (congrArg Subtype.val (congrArg Subtype.val he))
        · rintro ⟨d, hd⟩
          obtain ⟨j, hj⟩ := (S.face_none_iff d).mp ((Disk.mem_faceDarts ..).mp hd)
          exact ⟨j, Subtype.ext (Subtype.ext hj)⟩)
  simpa only [Fintype.card_fin, Fintype.card_coe] using! (Fintype.card_congr e).symm

omit [DecidableEq D] [DecidableEq F] in
theorem degree_filter (hm : 3 ≤ m) (x : S.Verts) :
    (S.disk hm).degree x = (Finset.univ.filter fun d => K.tail d = x.val ∧ S.keeps d).card := by
  unfold Disk.degree
  refine Finset.card_bij (fun d _ => d.val) ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hd).2,
      d.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro d hd
    obtain ⟨ht, hs⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨⟨d, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ht⟩, rfl⟩

omit [DecidableEq D] [DecidableEq F] in
theorem degree_full (hm : 3 ≤ m) (h : p.Full) (x : S.Verts)
    (hx : ¬ EndAt K p.dart.val x.val) : (S.disk hm).degree x = K.degree x.val := by
  rw [degree_filter, Disk.degree]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.left, fun hd => ⟨hd, h x hx d hd⟩⟩

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem outer_of_old (ho : ¬ S.takes none) (x : S.Darts) (hx : K.face x.val = none) :
    S.face x = none :=
  (S.face_none_iff x).mpr (x.property.resolve_left (fun h => ho (hx ▸ h)))

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem boundary_end (hm : 3 ≤ m) (x : S.Verts) (hx : EndAt K p.dart.val x.val) :
    (S.disk hm).OnBoundary x := by
  rcases hx with h | h
  · exact ⟨p.dart, Subtype.ext h.symm, p.outer⟩
  · exact ⟨S.next p.dart, (S.facial_step _).trans (Subtype.ext h.symm),
      (S.face_next _).trans p.outer⟩

omit [DecidableEq D] in
theorem regular (hm : 3 ≤ m) (ho : ¬ S.takes none) (h : p.Full) (hr : K.Regular) :
    (S.disk hm).Regular := by
  constructor
  · intro x hx
    have hn : ¬ EndAt K p.dart.val x.val := mt (p.boundary_end hm x) hx
    rw [p.degree_full hm h x hn]
    apply hr.1
    rintro ⟨d, hd, hf⟩
    exact hx ⟨⟨d, h x hn d hd⟩, Subtype.ext hd, outer_of_old ho _ hf⟩
  · intro f
    cases hf : f.val with
    | none => exact (ho (hf ▸ f.property)).elim
    | some g =>
      have hs : (S.disk hm).size f = K.size g := by
        unfold Disk.size
        refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
        · intro d hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((S.face_some_iff d f).mp (Finset.mem_filter.mp hd).2).trans hf⟩
        · intro d hd
          have he := (Finset.mem_filter.mp hd).2.trans hf.symm
          let d' : S.Darts := ⟨d, Or.inl (he.symm ▸ f.property)⟩
          exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_some_iff d' f).mpr he⟩, rfl⟩
      rw [hs]
      exact hr.2 g

noncomputable def marks (P : Finset D) : Finset S.Darts :=
  insert p.dart (Finset.univ.filter fun x => x.val ∈ P)

omit [DecidableEq V] [DecidableEq F] in
theorem mem_marks (P : Finset D) (x : S.Darts) : x ∈ p.marks P ↔ x = p.dart ∨ x.val ∈ P := by
  simp [marks]

theorem marked (hm : 3 ≤ m) (ho : ¬ S.takes none) (h : p.Full) {P : Finset D}
    (t : Marked K P) : Marked (S.disk hm) (p.marks P) where
  reg := p.regular hm ho h t.reg
  prop := S.disk_proper hm t.prop ho
  len := by rw [length]; exact hm
  rim x hx := by
    rcases (p.mem_marks P x).mp hx with rfl | hd
    · exact p.outer
    · exact outer_of_old ho x (t.rim _ hd)
  low x hx := by
    by_cases he : EndAt K p.dart.val x.val
    · exact ⟨p.dart, (p.mem_marks ..).mpr (Or.inl rfl), he.imp Subtype.ext Subtype.ext⟩
    rw [p.degree_full hm h x he] at hx
    obtain ⟨d, hd, hd'⟩ := t.low _ hx
    have hk : S.keeps d := by
      rcases hd' with e | e
      · exact h x he d e.symm
      · have hw := S.keeps_reverse _ (h x he _ e.symm)
        rwa [K.reverse_involutive] at hw
    exact ⟨⟨d, hk⟩, (p.mem_marks ..).mpr (Or.inr hd), hd'.imp Subtype.ext Subtype.ext⟩

omit [DecidableEq V] [DecidableEq F] in
theorem marks_card (P : Finset D) (h : p.dart.val ∉ P) :
    (p.marks P).card = (P.filter S.keeps).card + 1 := by
  unfold marks
  rw [Finset.card_insert_of_notMem (by simp [h])]
  congr 1
  refine Finset.card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · exact fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩
  · intro d hd
    obtain ⟨hd, hk⟩ := Finset.mem_filter.mp hd
    exact ⟨⟨d, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

end Port

namespace Cut
variable [DecidableEq V] [DecidableEq D] [DecidableEq F] {a : K.ChordArc} (c : Cut a)

noncomputable abbrev L := c.S.disk (by have := a.span_ge_two; omega)
noncomputable abbrev R := c.T.disk (by have := a.span_succ_lt; omega)

omit [DecidableEq V] [DecidableEq D] in
theorem full_left : c.left.Full := by
  intro x hx d hd
  apply (c.darts d).resolve_right
  intro h
  rw [EndAt, c.lval] at hx
  exact hx ((c.ends x.val).mp ⟨x.property, d, h, hd⟩)

omit [DecidableEq V] [DecidableEq D] in
theorem full_right : c.right.Full := by
  intro x hx d hd
  apply (c.darts d).resolve_left
  intro h
  rw [EndAt, c.rval, K.reverse_involutive, or_comm] at hx
  exact hx ((c.ends x.val).mp ⟨⟨d, h, hd⟩, x.property⟩)

theorem marked_left {P : Finset D} (h : Marked K P) : Marked c.L (c.left.marks P) :=
  c.left.marked _ c.outer.1 c.full_left h

theorem marked_right {P : Finset D} (h : Marked K P) : Marked c.R (c.right.marks P) :=
  c.right.marked _ c.outer.2 c.full_right h

omit [DecidableEq V] [DecidableEq D] in
theorem lengths : c.L.boundaryLength + c.R.boundaryLength = K.boundaryLength + 2 ∧
    c.L.boundaryLength < K.boundaryLength ∧ c.R.boundaryLength < K.boundaryLength := by
  unfold L R
  rw [Port.length, Port.length]
  have := a.span_succ_lt
  have := a.span_ge_two
  omega

omit [DecidableEq V] [DecidableEq D] in
theorem card_vertices : Fintype.card c.S.Verts + Fintype.card c.T.Verts = Fintype.card V + 2 := by
  classical
  let A := Finset.univ.filter c.S.keepsVertex
  let B := Finset.univ.filter c.T.keepsVertex
  have hu : A ∪ B = Finset.univ := by ext x; simpa [A, B] using c.vertices x
  have hi : A ∩ B = {K.tail a.chord, K.tail (K.reverse a.chord)} := by
    ext x; simpa [A, B] using c.ends x
  change Fintype.card (Subtype c.S.keepsVertex) + Fintype.card (Subtype c.T.keepsVertex) = _
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change A.card + B.card = _
  rw [← Finset.card_union_add_card_inter, hu, hi, Finset.card_univ, Finset.card_pair
    (K.endpoints_ne a.chord)]

omit [DecidableEq D] in
theorem interiors :
    c.L.interiorVertices.card + c.R.interiorVertices.card = K.interiorVertices.card := by
  have hv := c.card_vertices
  have hl := c.lengths.1
  have h₁ := c.L.card_interior_add_boundary
  have h₂ := c.R.card_interior_add_boundary
  have h := K.card_interior_add_boundary
  omega

theorem ports {P : Finset D} (h : Marked K P) :
    (c.left.marks P).card + (c.right.marks P).card = P.card + 2 ∧
    1 ≤ (c.left.marks P).card ∧ 1 ≤ (c.right.marks P).card := by
  have hx : a.chord ∉ P := fun e => a.isChord.2.2.1 (h.rim _ e)
  have hy : K.reverse a.chord ∉ P := fun e => a.isChord.2.2.2 (h.rim _ e)
  let A := P.filter c.S.keeps
  let B := P.filter c.T.keeps
  have hu : A ∪ B = P := by
    ext d
    simp only [A, B, Finset.mem_union, Finset.mem_filter, ← and_or_left, c.darts d, and_true]
  have hi : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d ha hb
    obtain ⟨hd, h₁⟩ := Finset.mem_filter.mp ha
    rcases (c.common d).mp ⟨h₁, (Finset.mem_filter.mp hb).2⟩ with rfl | rfl
    · exact hx hd
    · exact hy hd
  have hc := Finset.card_union_of_disjoint hi
  rw [hu] at hc
  rw [Port.marks_card _ _ (by rwa [c.lval]), Port.marks_card _ _ (by rwa [c.rval])]
  change A.card + 1 + (B.card + 1) = _ ∧ _
  omega

end Cut
end Pentagulation.Six.Cover
