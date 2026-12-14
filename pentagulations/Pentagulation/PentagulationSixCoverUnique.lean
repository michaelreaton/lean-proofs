import Pentagulation.PentagulationSixCoverPeel
import Pentagulation.PentagulationSixCoverThree

/-!
# Uniqueness up to a rooted isomorphism from a forced history
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G]
  [DecidableEq V] [DecidableEq F] [DecidableEq W] [DecidableEq G]
  {K : Disk V D F} {J : Disk W E G} {d : D} {e : E} {p : LowerProfiles.Profile}

theorem Reads.tri (r : Reads K d ⟨[4,4,4],0⟩) : Three K d :=
  ⟨r.reg,r.outer,r.len,r.card,congrArg LowerProfiles.Profile.surplus r.word⟩

theorem Trail.iso (z : Trail p) (r : Reads K d p) (s : Reads J e p) :
    ∃ a : Iso (frame K) (frame J), a.dart d = e := by
  induction z generalizing V D F W E G with
  | tri => exact r.tri.iso s.tri
  | @peel p k b l h test _ ih =>
    have len : 4 ≤ (shift p k).rim.length := by
      simp only [shift,List.length_append,List.length_drop,List.length_take]
      omega
    have u := r.shift_at h.1
    have v := s.shift_at h.1
    obtain ⟨_,_,_,_,_,a,r'⟩ := u.peel len (r.card.le.trans h.2.2) test
    obtain ⟨_,_,_,_,_,b,s'⟩ := v.peel len (s.card.le.trans h.2.2) test
    obtain ⟨f,hf⟩ := ih r' s'
    obtain ⟨g,hg⟩ := a.restore b (u.word.trans v.word.symm) f hf
    exact ⟨g,(J.next.injective.iterate k) ((g.iter _ _).symm.trans hg)⟩

theorem Profile.trail {i : Bool} (r : Profile K d i) :
    Trail (bare (orient K i) (port K d i)) := by
  rcases r.classify with h | h | h
  · rw [h]; exact trail_c3
  · rw [h]; exact trail_c4
  · rw [h]; exact trail_c5

theorem Profile.unique {i j : Bool} (r : Profile K d i) (s : Profile J e j)
    (h : bare (orient K i) (port K d i) = bare (orient J j) (port J e j)) :
    ∃ a : Iso (frame (orient K i)) (frame (orient J j)),
      a.dart (port K d i) = port J e j := by
  have u := r.leaf.marked.orient i
  have v := s.leaf.marked.orient j
  exact r.trail.iso ⟨u.reg,u.prop,u.rim _ (by simp),rfl⟩
    ⟨v.reg,v.prop,v.rim _ (by simp),h.symm⟩

end Pentagulation.Six.Cover
