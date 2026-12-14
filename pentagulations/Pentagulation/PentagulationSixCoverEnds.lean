import Pentagulation.PentagulationSixCoverBalance

/-!
# Expose both ends and retain their attachment data
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {c : Cut a} {b : c.R.ChordArc} {f : Cut b}
  {y : f.T.Darts} {n s : ℕ}

structure Whole (K : Disk V D F) (n s : ℕ) : Prop where
  marked : Marked K ∅
  chord : ¬ Chordless K
  len : K.boundaryLength = n + s
  count : K.interiorVertices.card + s = 14
  charge : K.surplus + s = 4
  room : s = 0 → Room K ∅ 4

theorem opened_whole (A : PentMap n (n + 14)) (hn : 19 ≤ n) :
    Whole (opened A hn) n ((opened A hn).boundaryOfDegree 5).card := by
  let K := opened A hn
  have hd (x) : K.degree x = 4 ∨ K.degree x = 5 := by
    obtain ⟨u, hu⟩ := A.map.openedSide_vert_some A.threeConnected (by omega) x
    unfold K opened
    rw [A.map.openedDisk_degree _ _ x u hu]
    split_ifs <;> simp
  have hf : (K.boundaryOfDegree 4).card = n :=
    A.map.opened_card_degree_four A.threeConnected _
  obtain ⟨he,hs⟩ := K.boundaryLength_eq_four_add_five (fun x _ => hd x)
  have h : Marked K ∅ := {
    reg := A.map.openedDisk_regular A.threeConnected _
    prop := A.map.openedDisk_proper A.threeConnected _
    len := by omega
    rim := by simp
    low := fun u hu => by have := hd u; omega }
  have hc := K.card_interior_add_boundary
  have hv : Fintype.card (A.map.openedSide A.threeConnected (by omega)).Verts = n + 14 :=
    A.map.card_openedVertices A.threeConnected _
  have := K.euler_interior_add_four_mul_boundary h.reg
  change Whole K n (K.boundaryOfDegree 5).card
  refine ⟨h, A.opened_not_chordless hn, by omega, by omega, by omega, fun e => ?_⟩
  refine ⟨fun x hx => ?_,by simp⟩
  have hn : K.degree x ≠ 5 := fun eq => by
    have := card_pos.mpr (show (K.boundaryOfDegree 5).Nonempty from
      ⟨x,mem_filter.mpr ⟨(K.mem_boundaryVertices _).mpr hx,eq⟩⟩)
    omega
  exact ((hd x).resolve_right hn).le

structure Ends (c : Cut a) {b : c.R.ChordArc} (f : Cut b) (y : f.T.Darts) : Prop where
  port : y.val = c.right.dart
  first : Leaf c.L c.left.dart
  side : Marked c.R {c.right.dart}
  second : Leaf f.L f.left.dart
  middle : Marked f.R {f.right.dart,y}
  strip : Band f.R f.right.dart y

omit [DecidableEq V] in
theorem Cut.no_marks (c : Cut a) :
    c.left.marks ∅ = {c.left.dart} ∧ c.right.marks ∅ = {c.right.dart} := by
  constructor <;> ext x <;> simp [Port.mem_marks]

theorem Whole.expose (h : Whole K n s) (hn : 19 ≤ n) :
    ∃ (a : K.ChordArc) (c : Cut a) (b : c.R.ChordArc) (f : Cut b) (y : f.T.Darts),
      Ends c f y := by
  obtain ⟨d,hd⟩ := K.outer_nonempty
  obtain ⟨a,c,hc,-⟩ := ChordArc.expose h.chord d hd
  have hl := c.marked_left h.marked
  have hr := c.marked_right h.marked
  rw [c.no_marks.1] at hl
  rw [c.no_marks.2] at hr
  have := h.count
  have := h.len
  have := c.lengths.1
  have := c.interiors
  have := hl.six (by simp)
  have := hr.six (by simp)
  have l : Leaf c.L c.left.dart := ⟨hl,hc,by omega⟩
  have hch : ¬ Chordless c.R := by
    intro h'
    have r : Leaf c.R c.right.dart := ⟨hr,h',by omega⟩
    have := l.size.sum r.size (by omega)
    omega
  have ho := hr.rim c.right.dart (by simp)
  obtain ⟨b,f,hf,hk⟩ := ChordArc.expose hch c.right.dart ho
  let y : f.T.Darts := ⟨c.right.dart,(f.darts _).resolve_left hk⟩
  have hy : f.right.dart ≠ y := fun e =>
    b.isChord.2.2.2 ((congrArg c.R.face (f.rval.symm.trans (congrArg Subtype.val e))).trans ho)
  have hl' := f.marked_left hr
  have hr' := f.marked_right hr
  rw [f.leaf_mark hk] at hl'
  have rm : f.right.marks {c.right.dart} = {f.right.dart,y} := f.right_mark y
  rw [rm] at hr'
  have := hl'.six (by simp)
  have := f.interiors
  refine ⟨a,c,b,f,y,rfl,l,hr,⟨hl',hf,by omega⟩,hr',band hr' hy (by omega) ?_⟩
  intro h₂
  have room := c.right_room h.marked (h.room (by omega))
  rw [c.no_marks.2] at room
  rw [← rm]
  exact f.right_room hr room

theorem Ends.gain (t : Ends c f y) (h : Whole K n s) (ha : Apart f.R f.right.dart y) :
    (∀ i, 5 ≤ valence c.L c.left.dart i + valence f.R y (!i)) ∧
    (∀ i, 5 ≤ valence f.L f.left.dart i + valence f.R f.right.dart (!i)) := by
  constructor
  · intro i
    rw [← f.right_free _ _ (ha.symm.off _),t.port,c.join]
    by_contra! he
    obtain ⟨_,hx,_⟩ := h.marked.low _ (by omega : K.degree (tip K a.chord i) ≤ 3)
    exact notMem_empty _ hx
  · intro i
    rw [f.join]
    by_contra! he
    obtain ⟨d,hd,ht⟩ := t.side.low _ (by omega : c.R.degree (tip c.R b.chord i) ≤ 3)
    rw [mem_singleton,← t.port] at hd
    subst d
    obtain ⟨k,hk⟩ := end_iff.mp ht
    apply ha (!i) k
    apply Subtype.ext
    rw [f.right_seam,hk,f.right_tip]

end Pentagulation.Six.Cover
