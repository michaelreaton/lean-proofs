import Pentagulation.PentagulationSixCoverOrient

/-!
# A strip is determined by its length and the first shared endpoint
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  [DecidableEq W] [DecidableEq E] [DecidableEq G]
  {K : Disk V D F} {J : Disk W E G} {d u : D} {e v : E} {i j k l r : Bool}

omit [DecidableEq V] [DecidableEq D] [DecidableEq W] [DecidableEq E] in
theorem Cut.combine {a : K.ChordArc} {b : J.ChordArc} (c : Cut a) (f : Cut b)
    {x : c.S.Darts} {y : c.T.Darts} {w : f.S.Darts} {z : f.T.Darts}
    (s : Iso (frame c.L) (twist (frame f.L) r))
    (t : Iso (frame c.R) (twist (frame f.R) r))
    (h : s.dart c.left.dart = f.left.dart) (g : t.dart c.right.dart = f.right.dart)
    (hx : s.dart x = w) (hy : t.dart y = z) :
    ∃ a : Iso (frame K) (twist (frame J) r), a.dart x.val = w.val ∧ a.dart y.val = z.val := by
  cases r
  · obtain ⟨a,ha,hb⟩ := c.sew.iso f.sew s t h g
    exact ⟨a,(ha x).trans (congrArg Subtype.val hx),(hb y).trans (congrArg Subtype.val hy)⟩
  · obtain ⟨a,ha,hb⟩ := c.sew.iso f.sew.flip s t h g
    exact ⟨a,(ha x).trans (congrArg Subtype.val hx),(hb y).trans (congrArg Subtype.val hy)⟩

theorem Zig.iso (s : Zig K d u i j) (t : Zig J e v k l)
    (len : K.boundaryLength = J.boundaryLength) (h : k = adjust r i) :
    l = adjust r j ∧
      ∃ a : Iso (frame K) (twist (frame J) r), a.dart d = e ∧ a.dart u = v := by
  induction s generalizing W E G k l with
  | one s =>
    cases t with
    | one t => exact ⟨by rw [h,adjust_not],s.iso t h⟩
    | more _ _ _ info => have := s.len; have := info.len; omega
  | more c s _ info ih =>
    cases t with
    | one t => have := t.len; have := info.len; omega
    | more f t z _ =>
      have hl := c.lengths.1
      have hr := f.lengths.1
      have := s.len
      have := t.len
      obtain ⟨a,ha,hb⟩ := s.iso t h
      obtain ⟨he,b,hc,hd⟩ := ih z (by omega) (by rw [h,adjust_not])
      exact ⟨he,c.combine f a b hb hc ha hd⟩

omit [DecidableEq D] [DecidableEq F] in
theorem Skew.unique (s : Skew K d i) (t : Skew K d j) : i = j := by
  by_contra h
  have he : i = !j := by cases i <;> cases j <;> simp_all
  exact (by decide : (3 : ℕ) ≠ 2) (s.1.symm.trans ((congrArg _ he).trans t.2))

theorem Long.reverse (s : Long K d u i j) (h : Marked K {d,u}) : Zig K u d j i := by
  have hu : u ≠ d := fun he => s.apart false false (by rw [he])
  have hr : Marked K {u,d} := by rwa [Finset.pair_comm]
  rcases band hr hu (by rw [s.empty]; decide) (fun he => by have := s.empty; omega) with
    ⟨p,q,t,_⟩ | ⟨k,l,t⟩
  · have := t.left j
    have := t.left (!j)
    have := s.right.1
    have := s.right.2
    omega
  · rcases t.info with ⟨a,_⟩ | a
    · have := s.len; have := a.len; omega
    · rwa [s.right.unique a.left,s.left.unique a.right]

end Pentagulation.Six.Cover
