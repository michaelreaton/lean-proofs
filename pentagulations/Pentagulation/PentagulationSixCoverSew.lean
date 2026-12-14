import Pentagulation.PentagulationSixModels
import Pentagulation.PentagulationLowerBridge

/-!
# Sewing an isomorphism along one chord

Both cut disks retain both darts of the chord. Their *outer* copies have
opposite directions. On deleting these copies from the two outer walks,
the predecessor of each copy goes to the successor of the other. This
description is symmetric under simultaneous reversal of all walks.
-/
namespace Pentagulation.Six.Cover

open LowerBridge

/-- Only the two dart permutations are needed to sew isomorphisms. -/
structure Frame (D : Type) where
  rev : Equiv.Perm D
  step : Equiv.Perm D

variable {D E L R X Y : Type}

def Frame.flip (A : Frame D) : Frame D := ⟨A.rev, A.step.symm⟩

def frame {V F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F) : Frame D :=
  ⟨K.reverse, K.next⟩

structure Iso (A : Frame D) (B : Frame E) where
  dart : D ≃ E
  rev : ∀ d, dart (A.rev d) = B.rev (dart d)
  step : ∀ d, dart (A.step d) = B.step (dart d)

structure Piece (A : Frame D) (B : Frame L) where
  port : L
  incl : L ↪ D
  rev : ∀ d, incl (B.rev d) = A.rev (incl d)
  stay : ∀ d, d ≠ port → B.step d ≠ port → A.step (incl d) = incl (B.step d)

structure Sew (A : Frame D) (B : Frame L) (C : Frame R) where
  left : Piece A B
  right : Piece A C
  seam : left.incl left.port = right.incl (C.rev right.port)
  back : right.incl right.port = left.incl (B.rev left.port)
  overlap : ∀ l r, left.incl l = right.incl r → l = left.port ∨ r = right.port
  cover : ∀ d, (∃ l, left.incl l = d) ∨ ∃ r, right.incl r = d
  lr : A.step (left.incl (B.step.symm left.port)) = right.incl (C.step right.port)
  rl : A.step (right.incl (C.step.symm right.port)) = left.incl (B.step left.port)
  ne : B.rev left.port ≠ left.port

variable {A : Frame D} {B : Frame L} {C : Frame R}
  {A' : Frame E} {B' : Frame X} {C' : Frame Y}

def Piece.flip (P : Piece A B) : Piece A.flip B.flip where
  port := P.port
  incl := P.incl
  rev := P.rev
  stay d hd he := by
    change A.step.symm _ = P.incl (B.step.symm d)
    change B.step.symm d ≠ P.port at he
    apply A.step.injective
    rw [Equiv.apply_symm_apply, P.stay _ he (by simpa using hd), Equiv.apply_symm_apply]

namespace Sew

def flip (S : Sew A B C) : Sew A.flip B.flip C.flip where
  left := S.left.flip
  right := S.right.flip
  seam := S.seam
  back := S.back
  overlap := S.overlap
  cover := S.cover
  lr := A.step.symm_apply_eq.mpr S.rl.symm
  rl := A.step.symm_apply_eq.mpr S.lr.symm
  ne := S.ne

/-- Paste arbitrary functions agreeing at the two common darts. -/
theorem paste (S : Sew A B C) (l : L → E) (r : R → E)
    (h : l S.left.port = r (C.rev S.right.port))
    (k : r S.right.port = l (B.rev S.left.port)) :
    ∃ f : D → E, (∀ x, f (S.left.incl x) = l x) ∧ ∀ y, f (S.right.incl y) = r y := by
  have agree (x y) (e : S.left.incl x = S.right.incl y) : l x = r y := by
    rcases S.overlap _ _ e with hx | hy
    · subst x
      rw [S.right.incl.injective (e.symm.trans S.seam), h]
    · subst y
      rw [S.left.incl.injective (e.trans S.back), k]
  have ex (d : D) : ∃ z, (∀ x, S.left.incl x = d → z = l x) ∧
      ∀ y, S.right.incl y = d → z = r y := by
    rcases S.cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨l x, fun _ e => congrArg l (S.left.incl.injective e).symm,
        fun y e => agree x y e.symm⟩
    · exact ⟨r y, fun x e => (agree x y e).symm,
        fun _ e => congrArg r (S.right.incl.injective e).symm⟩
  choose f hf using ex
  exact ⟨f, fun x => (hf _).1 x rfl, fun y => (hf _).2 y rfl⟩

theorem pasteIso (S : Sew A B C) (T : Sew A' B' C') (l : Iso B B') (r : Iso C C')
    (hl : l.dart S.left.port = T.left.port) (hr : r.dart S.right.port = T.right.port) :
    ∃ f : D → E, (∀ x, f (S.left.incl x) = T.left.incl (l.dart x)) ∧
      ∀ y, f (S.right.incl y) = T.right.incl (r.dart y) :=
  S.paste (fun x => T.left.incl (l.dart x)) (fun y => T.right.incl (r.dart y))
    (by rw [hl, r.rev, hr, T.seam]) (by rw [hr, l.rev, hl, T.back])

private theorem stay_or_jump (P : Piece A B) (Q : Piece A C)
    (P' : Piece A' B') (Q' : Piece A' C')
    (jump : A.step (P.incl (B.step.symm P.port)) = Q.incl (C.step Q.port))
    (jump' : A'.step (P'.incl (B'.step.symm P'.port)) = Q'.incl (C'.step Q'.port))
    (l : Iso B B') (r : Iso C C')
    (hl : l.dart P.port = P'.port) (hr : r.dart Q.port = Q'.port)
    (f : D → E) (fl : ∀ x, f (P.incl x) = P'.incl (l.dart x))
    (fr : ∀ y, f (Q.incl y) = Q'.incl (r.dart y))
    (x : L) (hx : x ≠ P.port) : f (A.step (P.incl x)) = A'.step (f (P.incl x)) := by
  rw [fl]
  by_cases h : B.step x = P.port
  · have h' : B'.step (l.dart x) = P'.port := by rw [← l.step, h, hl]
    rw [B.step.eq_symm_apply.mpr h, jump, fr, r.step, hr, ← jump',
      ← B.step.eq_symm_apply.mpr h, B'.step.eq_symm_apply.mpr h']
  · rw [P.stay _ hx h, fl, l.step, P'.stay _ (by rwa [← hl, ne_eq, EmbeddingLike.apply_eq_iff_eq])
      (by rwa [← l.step, ← hl, ne_eq, EmbeddingLike.apply_eq_iff_eq])]

def IsoInv (l : Iso B B') : Iso B' B where
  dart := l.dart.symm
  rev x := l.dart.injective (by rw [Equiv.apply_symm_apply, l.rev, Equiv.apply_symm_apply])
  step x := l.dart.injective (by rw [Equiv.apply_symm_apply, l.step, Equiv.apply_symm_apply])

/-- The glued dart bijection restricts to the prescribed maps on both sides.
This extra conclusion allows the next chord to be glued without re-rooting. -/
theorem iso (S : Sew A B C) (T : Sew A' B' C') (l : Iso B B') (r : Iso C C')
    (hl : l.dart S.left.port = T.left.port) (hr : r.dart S.right.port = T.right.port) :
    ∃ e : Iso A A', (∀ x, e.dart (S.left.incl x) = T.left.incl (l.dart x)) ∧
      ∀ y, e.dart (S.right.incl y) = T.right.incl (r.dart y) := by
  obtain ⟨f, fl, fr⟩ := S.pasteIso T l r hl hr
  obtain ⟨g, gl, gr⟩ := T.pasteIso S (IsoInv l) (IsoInv r)
    (l.dart.symm_apply_eq.mpr hl.symm) (r.dart.symm_apply_eq.mpr hr.symm)
  let e : D ≃ E := {
    toFun := f
    invFun := g
    left_inv := by
      intro d
      rcases S.cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [fl, gl]; simp [IsoInv]
      · rw [fr, gr]; simp [IsoInv]
    right_inv := by
      intro d
      rcases T.cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [gl, fl]; simp [IsoInv]
      · rw [gr, fr]; simp [IsoInv] }
  refine ⟨⟨e, ?_, ?_⟩, fl, fr⟩
  · intro d
    change f (A.rev d) = A'.rev (f d)
    rcases S.cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← S.left.rev, fl, fl, l.rev, T.left.rev]
    · rw [← S.right.rev, fr, fr, r.rev, T.right.rev]
  · intro d
    change f (A.step d) = A'.step (f d)
    have left := stay_or_jump _ _ _ _ S.lr T.lr l r hl hr f fl fr
    have right := stay_or_jump _ _ _ _ S.rl T.rl r l hr hl f fr fl
    have hne : C.rev S.right.port ≠ S.right.port := by
      intro h
      exact S.ne (S.left.incl.injective (S.back.symm.trans (by rw [S.seam, h])))
    rcases S.cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases h : x = S.left.port
      · rw [h, S.seam]; exact right _ hne
      · exact left _ h
    · by_cases h : y = S.right.port
      · rw [h, S.back]; exact left _ S.ne
      · exact right _ h

end Sew

/-- At most six codes suffice. The six known examples must exhaust the codes,
even if we do not know which code each example has. -/
theorem cover_of_codes (n : ℕ) (hn : 19 ≤ n) (c : PentMap n (n + 14) → Fin 6)
    (h : ∀ A B, c A = c B → Isomorphic A B) (A : PentMap n (n + 14)) :
    ∃ i, Isomorphic A (model n hn i) := by
  have hi : Function.Injective (c ∘ model n hn) :=
    fun i j e => model_distinct n hn i j (h _ _ e)
  obtain ⟨i, e⟩ := Finite.surjective_of_injective hi (c A)
  exact ⟨i, h _ _ e.symm⟩

end Pentagulation.Six.Cover
