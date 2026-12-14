import Pentagulation.PentagulationSixCoverArms

/-!
# Pass from a nested pair of seams to symmetric attachment data
-/
namespace Pentagulation.Six.Cover
variable {D L R M X : Type} {A : Frame D} {B : Frame L} {C : Frame R} {H : Frame M}
  {G : Frame X}

namespace Sew

theorem toRight (s : Sew A B C) (d : L) (hd : B.step d = s.left.port) :
    A.step (s.left.incl d) = s.right.incl (C.step s.right.port) := by
  rw [B.step.eq_symm_apply.mpr hd,s.lr]

theorem toLeft (s : Sew A B C) (d : R) (hd : C.step d = s.right.port) :
    A.step (s.right.incl d) = s.left.incl (B.step s.left.port) := by
  rw [C.step.eq_symm_apply.mpr hd,s.rl]

def arms (s : Sew A B G) (t : Sew G C H) (x : M) (eq : t.right.incl x = s.right.port)
    (ne : x ≠ t.right.port) (nr : x ≠ H.rev t.right.port)
    (nx : H.step x ≠ t.right.port) (ny : H.step t.right.port ≠ x) :
    Arms A B C H s.left.port t.left.port x t.right.port := by
  let i := fun z => s.right.incl (t.right.incl z)
  have away (d) : t.left.incl d ≠ s.right.port := by
    intro h
    rw [← eq] at h
    rcases t.overlap _ _ h with u | u
    · rw [u,t.seam] at h; exact nr (t.right.incl.injective h.symm)
    · exact ne u
  have off (d) (h : d ≠ x) : t.right.incl d ≠ s.right.port := by
    rwa [← eq,ne_eq,EmbeddingLike.apply_eq_iff_eq]
  let l : Arm A B H i s.left.port x := {
    j := s.left.incl
    rev := s.left.rev
    seam := by unfold i; rw [s.seam,t.right.rev,eq]
    back := by unfold i; rw [eq,s.back]
    ne := s.ne
    stay := s.left.stay
    start := fun d h => by unfold i; rw [s.toRight d h,← eq,t.right.stay x ne nx]
    finish := fun d h => by
      apply s.toLeft
      have hd : d ≠ t.right.port := by rintro rfl; exact ny h
      rw [t.right.stay _ hd (h ▸ ne : H.step d ≠ t.right.port),h,eq] }
  let r : Arm A C H i t.left.port t.right.port := {
    j := fun d => s.right.incl (t.left.incl d)
    rev := fun d => by rw [t.left.rev,s.right.rev]
    seam := by unfold i; rw [t.seam]
    back := by unfold i; rw [t.back]
    ne := t.ne
    stay := fun d hd he => by rw [s.right.stay _ (away _) (by rw [t.left.stay _ hd he]; exact away _),
      t.left.stay _ hd he]
    start := fun d h => by
      unfold i
      rw [s.right.stay _ (away _) (by rw [t.toRight _ h]; exact off _ ny),t.toRight _ h]
    finish := fun d h => by
      have hd : d ≠ x := by rintro rfl; exact nx h
      unfold i
      rw [s.right.stay _ (off d hd) (by rw [t.toLeft _ h]; exact away _),t.toLeft _ h] }
  refine ⟨i,fun d => by unfold i; rw [t.right.rev,s.right.rev],l,r,?_,?_,?_⟩
  · intro d a b c e
    unfold i
    rw [s.right.stay _ (off _ a) (by rw [t.right.stay _ b e]; exact off _ c),t.right.stay _ b e]
  · intro d
    rcases s.cover d with h | ⟨z,rfl⟩
    · exact Or.inl h
    rcases t.cover z with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inr (Or.inl ⟨_,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,rfl⟩)
  · intro T a b c al ar bl br
    obtain ⟨f,hb,hc⟩ := t.paste b c bl br
    obtain ⟨g,ha,hf⟩ := s.paste a f (by rw [← eq,← t.right.rev,hc,al])
      (by rw [← eq,hc,ar])
    exact ⟨g,ha,fun z => (hf _).trans (hb z),fun z => (hf _).trans (hc z)⟩

end Sew
end Pentagulation.Six.Cover
