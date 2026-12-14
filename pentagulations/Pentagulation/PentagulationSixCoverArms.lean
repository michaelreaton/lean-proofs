import Pentagulation.PentagulationSixCoverSew

/-!
# Sewing two disjoint ends in either order

A nested pair of seams gives three embedded pieces. The transitions
below describe the two attachments symmetrically, so exchanging the
caps requires no new construction of the intermediate disk.
-/
namespace Pentagulation.Six.Cover
variable {D L R M E U V N : Type} {A : Frame D} {B : Frame L} {C : Frame R} {H : Frame M}
  {A' : Frame E} {B' : Frame U} {C' : Frame V} {H' : Frame N}

structure Arm (A : Frame D) (B : Frame L) (H : Frame M) (i : M → D) (p : L) (x : M) where
  j : L → D
  rev : ∀ d, j (B.rev d) = A.rev (j d)
  seam : j p = i (H.rev x)
  back : i x = j (B.rev p)
  ne : B.rev p ≠ p
  stay : ∀ d, d ≠ p → B.step d ≠ p → A.step (j d) = j (B.step d)
  start : ∀ d, B.step d = p → A.step (j d) = i (H.step x)
  finish : ∀ d, H.step d = x → A.step (i d) = j (B.step p)

structure Arms (A : Frame D) (B : Frame L) (C : Frame R) (H : Frame M)
    (p : L) (q : R) (x y : M) where
  i : M → D
  rev : ∀ d, i (H.rev d) = A.rev (i d)
  left : Arm A B H i p x
  right : Arm A C H i q y
  stay : ∀ d, d ≠ x → d ≠ y → H.step d ≠ x → H.step d ≠ y → A.step (i d) = i (H.step d)
  cover : ∀ d, (∃ z, left.j z = d) ∨ (∃ z, right.j z = d) ∨ ∃ z, i z = d
  paste : ∀ {T : Type} (l : L → T) (r : R → T) (m : M → T),
    l p = m (H.rev x) → m x = l (B.rev p) → r q = m (H.rev y) → m y = r (C.rev q) →
    ∃ f : D → T, (∀ z, f (left.j z) = l z) ∧ (∀ z, f (right.j z) = r z) ∧
      ∀ z, f (i z) = m z

variable {p : L} {q : R} {x y : M} {p' : U} {q' : V} {x' y' : N}

namespace Arms

def swap (s : Arms A B C H p q x y) : Arms A C B H q p y x where
  i := s.i
  rev := s.rev
  left := s.right
  right := s.left
  stay d a b c e := s.stay d b a e c
  cover d := by have := s.cover d; tauto
  paste l r m a b c e := by
    obtain ⟨f,u,v,w⟩ := s.paste r l m c e a b
    exact ⟨f,v,u,w⟩

variable (s : Arms A B C H p q x y) (t : Arms A' B' C' H' p' q' x' y')
  (l : Iso B B') (r : Iso C C') (m : Iso H H')
  (hl : l.dart p = p') (hr : r.dart q = q') (hx : m.dart x = x') (hy : m.dart y = y')
include hl hr hx hy

theorem matchPieces :
    ∃ f : D → E, (∀ z, f (s.left.j z) = t.left.j (l.dart z)) ∧
      (∀ z, f (s.right.j z) = t.right.j (r.dart z)) ∧ ∀ z, f (s.i z) = t.i (m.dart z) :=
  s.paste (fun z => t.left.j (l.dart z)) (fun z => t.right.j (r.dart z))
    (fun z => t.i (m.dart z))
    (by rw [hl,m.rev,hx,t.left.seam]) (by rw [hx,l.rev,hl,t.left.back])
    (by rw [hr,m.rev,hy,t.right.seam]) (by rw [hy,r.rev,hr,t.right.back])

omit hl hr hx hy in
private theorem side {i : M → D} {j : N → E} (a : Arm A B H i p x) (b : Arm A' B' H' j p' x')
    (hl : l.dart p = p') (hx : m.dart x = x') (f : D → E)
    (fl : ∀ z, f (a.j z) = b.j (l.dart z)) (fm : ∀ z, f (i z) = j (m.dart z))
    (z : L) (hz : z ≠ p) : f (A.step (a.j z)) = A'.step (f (a.j z)) := by
  rw [fl]
  by_cases h : B.step z = p
  · rw [a.start z h, fm,m.step,hx,b.start _ (by rw [← l.step,h,hl])]
  · rw [a.stay _ hz h, fl,l.step,b.stay _ (by rwa [← hl,ne_eq,EmbeddingLike.apply_eq_iff_eq])
      (by rwa [← l.step,← hl,ne_eq,EmbeddingLike.apply_eq_iff_eq])]

include s t in
theorem iso : Nonempty (Iso A A') := by
  obtain ⟨f,fl,fr,fm⟩ := s.matchPieces t l r m hl hr hx hy
  obtain ⟨g,gl,gr,gm⟩ := t.matchPieces s (Sew.IsoInv l) (Sew.IsoInv r) (Sew.IsoInv m)
    (l.dart.symm_apply_eq.mpr hl.symm) (r.dart.symm_apply_eq.mpr hr.symm)
    (m.dart.symm_apply_eq.mpr hx.symm) (m.dart.symm_apply_eq.mpr hy.symm)
  let e : D ≃ E := {
    toFun := f
    invFun := g
    left_inv := by
      intro d
      rcases s.cover d with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
      · rw [fl,gl]; simp [Sew.IsoInv]
      · rw [fr,gr]; simp [Sew.IsoInv]
      · rw [fm,gm]; simp [Sew.IsoInv]
    right_inv := by
      intro d
      rcases t.cover d with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
      · rw [gl,fl]; simp [Sew.IsoInv]
      · rw [gr,fr]; simp [Sew.IsoInv]
      · rw [gm,fm]; simp [Sew.IsoInv] }
  refine ⟨e,?_,?_⟩
  · intro d
    change f (A.rev d) = A'.rev (f d)
    rcases s.cover d with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rw [← s.left.rev,fl,fl,l.rev,t.left.rev]
    · rw [← s.right.rev,fr,fr,r.rev,t.right.rev]
    · rw [← s.rev,fm,fm,m.rev,t.rev]
  · intro d
    change f (A.step d) = A'.step (f d)
    have L := side l m s.left t.left hl hx f fl fm
    have R := side r m s.right t.right hr hy f fr fm
    have M (z : _) : f (A.step (s.i z)) = A'.step (f (s.i z)) := by
      by_cases h : z = x
      · rw [h,s.left.back]; exact L _ s.left.ne
      by_cases k : z = y
      · rw [k,s.right.back]; exact R _ s.right.ne
      rw [fm]
      by_cases u : H.step z = x
      · rw [s.left.finish _ u,fl,l.step,hl,t.left.finish _ (by rw [← m.step,u,hx])]
      by_cases v : H.step z = y
      · rw [s.right.finish _ v,fr,r.step,hr,t.right.finish _ (by rw [← m.step,v,hy])]
      rw [s.stay _ h k u v,fm,m.step,t.stay _
        (by rwa [← hx,ne_eq,EmbeddingLike.apply_eq_iff_eq])
        (by rwa [← hy,ne_eq,EmbeddingLike.apply_eq_iff_eq])
        (by rwa [← m.step,← hx,ne_eq,EmbeddingLike.apply_eq_iff_eq])
        (by rwa [← m.step,← hy,ne_eq,EmbeddingLike.apply_eq_iff_eq])]
    rcases s.cover d with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · by_cases h : z = p
      · rw [h,s.left.seam]; exact M _
      · exact L _ h
    · by_cases h : z = q
      · rw [h,s.right.seam]; exact M _
      · exact R _ h
    · exact M z

end Arms
end Pentagulation.Six.Cover
