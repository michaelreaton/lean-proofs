import Pentagulation.PentagulationSixCoverSketch

/-!
# Coverage and the exact count of minimum pentagulations
-/
namespace Pentagulation.Six
open LowerBridge LowerBridge.Disk
open scoped Classical

namespace Cover

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {c : Cut a} {b : c.R.ChordArc} {f : Cut b}
  {y : f.T.Darts} {n s : ℕ} {i j : Bool}

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem Apart.separate {d e : D} (h : Apart K d e) :
    d ≠ e ∧ d ≠ K.reverse e ∧ K.next d ≠ e ∧ K.next e ≠ d ∧
    K.next.symm d ≠ e ∧ K.next.symm e ≠ d := by
  have hx : K.next d ≠ e := fun g =>
    h true false ((K.facial_step d).symm.trans (congrArg K.tail g))
  have hy : K.next e ≠ d := fun g =>
    h false true ((congrArg K.tail g.symm).trans (K.facial_step e))
  exact ⟨fun g => h false false (congrArg K.tail g),
    fun g => h false true (congrArg K.tail g),hx,hy,
    fun g => hy (K.next.symm_apply_eq.mp g).symm,
    fun g => hx (K.next.symm_apply_eq.mp g).symm⟩

theorem Ends.attach (t : Ends c f y) (l : Long f.R f.right.dart y i j) (r : Bool) :
    Nonempty (Arms (twist (frame K) r) (twist (frame f.L) r) (twist (frame c.L) r)
      (twist (frame f.R) r) f.left.dart c.left.dart f.right.dart y) := by
  obtain ⟨h,g,x,z,x',z'⟩ := l.apart.symm.separate
  cases r
  · exact ⟨(c.sew.arms f.sew y t.port h g x z).swap⟩
  · exact ⟨(c.sew.flip.arms f.sew.flip y t.port h g x' z').swap⟩

theorem Whole.sketch (h : Whole K n s) (hn : 19 ≤ n) :
    Nonempty (Sketch (frame K) n) := by
  obtain ⟨a,c,b,f,y,i,j,t,z,l,hc,hf⟩ := h.profiles hn
  let A : Cap := ⟨board f.L,f.left.dart,i,hf⟩
  let B : Cap := ⟨board c.L,c.left.dart,j,hc⟩
  refine ⟨A,B,board f.R,f.right.dart,y,z,l.reverse t.middle,?_,t.attach l⟩
  rw [A.weight,B.weight]
  change f.L.boundaryLength + f.L.interiorVertices.card +
      (c.L.boundaryLength + c.L.interiorVertices.card) + f.R.boundaryLength = n + 18
  have := c.lengths.1
  have := f.lengths.1
  have := h.len
  have := h.count
  have := c.interiors
  have := f.interiors
  have := l.empty
  omega

noncomputable def sketch (hn : 19 ≤ n) (A : PentMap n (n + 14)) :
    Sketch (frame (opened A hn)) n := Classical.choice ((opened_whole A hn).sketch hn)

theorem same_code (hn : 19 ≤ n) (A B : PentMap n (n + 14))
    (h : (sketch hn A).code = (sketch hn B).code) : Isomorphic A B := by
  obtain ⟨r,⟨e⟩⟩ := (sketch hn A).iso (sketch hn B) h
  cases r
  · exact opened_iso A B hn e
  · exact opened_flip_iso A B hn e

end Cover

/-- Every minimum pentagulation in the stable range belongs to one of
the six explicit families. -/
theorem cover (n : ℕ) (hn : 19 ≤ n) (A : PentMap n (n + 14)) :
    ∃ i, Isomorphic A (model n hn i) :=
  Cover.cover_of_codes n hn (fun B => (Cover.sketch hn B).code) (Cover.same_code hn) A

/-- Exactly six classes up to map isomorphism, with reflection allowed. -/
theorem six_theorem : SixTheorem :=
  fun n hn => exactlySix_of_cover n hn (cover n hn)

end Pentagulation.Six
