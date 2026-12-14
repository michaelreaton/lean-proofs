import Pentagulation.PentagulationSixCoverBand

/-!
# Forced alternation and the complete middle dichotomy
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {d e : D} {i j k : Bool}
  {c : Cut a} {x : c.S.Darts} {y : c.T.Darts}

theorem alternate (h : Marked K {x.val,y.val}) (t : Triangle c.L x c.left.dart i)
    (z : Zig c.R c.right.dart y k j) : k = !i := by
  by_contra hn
  have eq : k = i := by cases k <;> cases i <;> simp_all
  subst k
  have low : valence c.R c.right.dart (!i) = 2 ∧
      ¬ EndAt c.R y (tip c.R c.right.dart (!i)) := by
    rcases z.info with ⟨r,_⟩ | r
    · exact ⟨r.deg _,r.left⟩
    · exact ⟨r.left.2,r.apart.off _⟩
  have drop := Cut.dropped (c := c) (x := x) (y := y) h i t.right low.2
  rw [show valence c.L c.left.dart i = 2 from t.deg _, low.1] at drop
  omega

theorem prepend (h : Marked K {x.val,y.val}) (t : Triangle c.L x c.left.dart i)
    (z : Zig c.R c.right.dart y k j) : Zig K x.val y.val i j := by
  have eq := alternate (c := c) h t z
  subst k
  refine Zig.more c t z ?_
  have len := c.lengths.1
  have int := c.interiors
  have hl := t.len
  have hi := t.empty
  have hleft : Skew K x.val i := by
    have h₂ : valence c.R c.right.dart i = 2 := by
      rcases z.info with ⟨r,_⟩ | r
      · exact r.deg _
      · simpa only [Bool.not_not] using r.left.2
    exact ⟨by rw [Cut.left_gain t, h₂], (c.left_free _ _ t.left).trans (t.deg _)⟩
  rcases z.info with ⟨r,hj⟩ | r
  · have hr := r.len
    have hw := r.empty
    refine ⟨by omega, by omega, ?_, hleft, ?_⟩
    · intro b l he
      obtain ⟨s,hs,ht⟩ := Cut.shared_iff (c := c) x y b l he
      by_cases hsi : s = i
      · subst s
        exact t.right (end_iff.mpr ⟨b,hs.symm⟩)
      · have hs' : s = !i := by cases s <;> cases i <;> simp_all
        rw [hs'] at ht
        exact r.left (end_iff.mpr ⟨l,ht.symm⟩)
    · subst j
      refine ⟨?_,?_⟩
      · rw [Cut.right_gain r, show valence c.L c.left.dart _ = 2 from t.deg _]
      · rw [show (!(!(!i))) = !i by simp, c.right_free _ _ r.right]
        exact r.deg _
  · have hr := r.len
    have hw := r.empty
    exact ⟨by omega, by omega, Cut.apart_right x r.apart, hleft,
      (c.right_free _ _ (r.apart.symm.off _)).trans r.right.1,
      (c.right_free _ _ (r.apart.symm.off _)).trans r.right.2⟩

/-- In the presence of two middle interiors all rim positions are
ordinary, so a port endpoint must still have room for one more edge. -/
def Tight (K : Disk V D F) (d e : D) :=
  K.interiorVertices.card = 2 → Room K {d,e} 4

theorem no_tri_short (h : Marked K {x.val,y.val}) (hr : Tight K x.val y.val)
    (t : Triangle c.L x c.left.dart i) (s : Short c.R c.right.dart y) : False := by
  obtain ⟨p,q,r,hb⟩ := s
  have drop := Cut.dropped (c := c) (x := x) (y := y) h i t.right (r.apart.off _)
  rw [show valence c.L c.left.dart i = 2 from t.deg _, r.left] at drop
  have hi := c.interiors
  have hl := t.empty
  have hk : K.interiorVertices.card = 2 := by omega
  have hu := (hr hk).port x.val (by simp) i
  rw [Cut.left_gain t, r.left] at hu
  omega

theorem no_level_zig {p : ℕ} (h : Marked K {x.val,y.val}) (hr : Tight K x.val y.val)
    (l : Level c.L x c.left.dart p p)
    (hl : (c.L.interiorVertices.card = 0 ∧ c.L.boundaryLength = 4 ∧ p = 2) ∨
        (c.L.interiorVertices.card = 2 ∧ c.L.boundaryLength = 6 ∧ p = 3))
    (z : Zig c.R c.right.dart y i j) : False := by
  have hd := Cut.dropped (c := c) (x := x) (y := y) h i (l.apart.symm.off _)
  have hi := c.interiors
  rcases z.info with ⟨r,_⟩ | r
  · have hw := r.empty
    specialize hd r.left
    rw [l.right, show valence c.R c.right.dart (!i) = 2 from r.deg _] at hd
    have hu := (hr (by omega)).port y.val (by simp) (!i)
    rw [Cut.right_gain r,l.right] at hu
    omega
  · have hw := r.empty
    specialize hd (r.apart.off _)
    rw [l.right,r.left.2] at hd
    have h₁ := c.join (!i)
    rw [l.right,Bool.not_not,r.left.1] at h₁
    have ho : K.OnBoundary (tip K a.chord (!i)) := by
      cases i
      · exact a.isChord.2.1
      · exact a.isChord.1
    have := (hr (by omega)).rim _ ho
    omega

theorem join_levels {p : ℕ} (h : Marked K {x.val,y.val}) (hr : Tight K x.val y.val)
    (hj : K.interiorVertices.card ≤ 2) (l : Level c.L x c.left.dart p p)
    (hl : (c.L.interiorVertices.card = 0 ∧ c.L.boundaryLength = 4 ∧ p = 2) ∨
        (c.L.interiorVertices.card = 2 ∧ c.L.boundaryLength = 6 ∧ p = 3))
    (s : Short c.R c.right.dart y) : Short K x.val y.val := by
  obtain ⟨q,r,u,hu⟩ := s
  have hd := Cut.dropped (c := c) (x := x) (y := y) h false
    (l.apart.symm.off _) (u.apart.off _)
  rw [l.right,u.left] at hd
  have hi := c.interiors
  have hb := c.lengths.1
  have h₂ : K.interiorVertices.card = 2 := by omega
  have hj' := c.join false
  rw [l.right,u.left] at hj'
  have := (hr h₂).rim _ (show K.OnBoundary (tip K a.chord false) from a.isChord.1)
  refine ⟨p,r,⟨Cut.apart_left l.apart y,fun b =>
    (c.left_free _ _ (l.apart.off b)).trans (l.left b),
    fun b => (c.right_free _ _ (u.apart.symm.off b)).trans (u.right b)⟩, Or.inr ?_⟩
  omega

theorem band (h : Marked K {d,e}) (hne : d ≠ e) (hj : K.interiorVertices.card ≤ 2)
    (hr : Tight K d e) : Band K d e := by
  induction eqb : K.boundaryLength using Nat.strong_induction_on generalizing V D F with
  | ind b ih =>
    by_cases ch : Chordless K
    · rcases piece_shape h hne ch hj with ⟨i,t⟩ | ⟨p,l,hl⟩
      · exact Or.inr ⟨_,_,Zig.one t⟩
      · exact Or.inl ⟨p,p,l,by omega⟩
    obtain ⟨a,c,x,y,hc,rfl,rfl,hx,hy,tl,tr⟩ := expose_pair h hj ch
    have hi := c.interiors
    have htr : Tight c.R c.right.dart y := by
      intro h₂
      have r := c.right_room h (hr (by omega))
      refine ⟨r.rim,fun z hz => r.port z ?_⟩
      rw [Port.mem_marks]
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inl rfl
      · rw [mem_singleton] at hz
        subst z
        exact Or.inr (by simp)
    have hr' := ih c.R.boundaryLength (c.lengths.2.2.trans_eq eqb)
      tr hy.symm (by omega) htr rfl
    rcases piece_shape tl hx hc (by omega) with ⟨i,t⟩ | ⟨p,l,hl⟩
    · rcases hr' with s | ⟨k,j,z⟩
      · exact (no_tri_short (c := c) h hr t s).elim
      · exact Or.inr ⟨_,_,prepend (c := c) h t z⟩
    · rcases hr' with s | ⟨k,j,z⟩
      · exact Or.inl (join_levels (c := c) h hr hj l hl s)
      · exact (no_level_zig (c := c) h hr l hl z).elim

end Pentagulation.Six.Cover
