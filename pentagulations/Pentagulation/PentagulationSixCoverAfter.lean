import Pentagulation.PentagulationSixCoverRoot
import Pentagulation.PentagulationSixCoverRecover

/-!
# A rooted isomorphism after peeling gives one before peeling

An old boundary dart in the child has its original degree specified by
the parent word. Any other vertex except the pivot, unless represented
by an old boundary position, used to be interior and had degree five.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G]
  {K : Disk V D F} {J : Disk W E G} {d : D} {e : E}

theorem Iso.iter (a : Iso (frame K) (frame J)) (x : D) (i : ℕ) :
    a.dart ((K.next^[i]) x) = (J.next^[i]) (a.dart x) :=
  Function.Semiconj.iterate_right (show Function.Semiconj a.dart K.next J.next from a.step) i x

variable [DecidableEq V] [DecidableEq F] [DecidableEq W] [DecidableEq G]

theorem bare_length (K : Disk V D F) (d : D) : (bare K d).rim.length = K.boundaryLength := by
  simp [bare,boundaryWord]

theorem length_of_bare (h : bare K d = bare J e) : K.boundaryLength = J.boundaryLength := by
  rw [← bare_length K d,h,bare_length]

theorem degree_of_bare (h : bare K d = bare J e) (i : ℕ) (hi : i < K.boundaryLength) :
    K.degree (K.tail ((K.next^[i]) d)) = J.degree (J.tail ((J.next^[i]) e)) := by
  have h₁ : i < (bare K d).rim.length := by rwa [bare_length]
  have h₂ : i < (bare J e).rim.length := h ▸ h₁
  have he : (bare K d).rim[i] = (bare J e).rim[i] := by simp only [h]
  simp [bare,boundaryWord] at he
  exact he

variable {m n : ℕ} {C : K.Fence m} {B : J.Fence n} {S : C.Side} {T : B.Side}
  {hm : 3 ≤ m} {hn : 3 ≤ n} {x : S.Darts} {y : T.Darts}

structure After (S : C.Side) (hm : 3 ≤ m) (d : D) (x : S.Darts) : Prop where
  del : Deletes S (K.tail d)
  reg : K.Regular
  len : 3 ≤ K.boundaryLength
  outer : K.face d = none
  root : (S.disk hm).face x = none
  old : ∀ k, k+2 < K.boundaryLength →
    ((((S.disk hm).next)^[k]) x).val = (K.next^[k+1]) d

namespace After

variable (p : After S hm d x) (q : After T hn e y)

include p in
theorem old_tail (k : ℕ) (hk : k+1 < K.boundaryLength) :
    K.tail (((((S.disk hm).next)^[k]) x).val) = K.tail ((K.next^[k+1]) d) := by
  cases k with
  | zero => rw [p.old 0 (by have := p.len; omega)]
  | succ k =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' K.next (k+1), K.facial_step]
    exact (congrArg Subtype.val ((S.disk hm).facial_step _)).trans
      (congrArg (K.tail ∘ K.reverse) (p.old k hk))

include p q in
theorem boundary (h : bare K d = bare J e) (a : Iso (frame (S.disk hm)) (frame (T.disk hn)))
    (ha : a.dart x = y) (z : S.Darts) (hz : K.OnBoundary (K.tail z.val)) :
    J.OnBoundary (J.tail (a.dart z).val) ∧
      K.degree (K.tail z.val) = J.degree (J.tail (a.dart z).val) := by
  obtain ⟨r,hr⟩ := (K.boundaryIndex d p.outer).surjective
    ⟨_,(K.mem_boundaryVertices _).mpr hz⟩
  have h₀ := congrArg Subtype.val hr
  rw [K.boundaryIndex_val] at h₀
  have h₁ : r.val ≠ 0 := fun h' => (p.del.off z).1 (by rw [h'] at h₀; exact h₀.symm)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  rw [hk] at h₀
  have hb : k+1 < K.boundaryLength := by have := r.isLt; omega
  have he : (S.disk hm).tail (((S.disk hm).next^[k]) x) = (S.disk hm).tail z :=
    Subtype.ext ((p.old_tail k hb).trans h₀)
  have ht := a.tail_eq he
  rw [a.iter,ha] at ht
  have ht' : J.tail (a.dart z).val = J.tail ((J.next^[k+1]) e) :=
    (congrArg Subtype.val ht.symm).trans (q.old_tail _ (by rwa [← length_of_bare h]))
  rw [ht']
  exact ⟨⟨_,rfl,(J.face_iterate ..).trans q.outer⟩,
    (congrArg K.degree h₀.symm).trans (degree_of_bare h _ hb)⟩

include p q in
theorem degree (h : bare K d = bare J e) (a : Iso (frame (S.disk hm)) (frame (T.disk hn)))
    (ha : a.dart x = y) (z : S.Darts) :
    K.degree (K.tail z.val) = J.degree (J.tail (a.dart z).val) := by
  by_cases hz : K.OnBoundary (K.tail z.val)
  · exact (p.boundary q h a ha z hz).2
  have hz' : ¬ J.OnBoundary (J.tail (a.dart z).val) := by
    intro he
    have := (q.boundary p h.symm (Sew.IsoInv a) (a.dart.symm_apply_eq.mpr ha.symm) _ he).1
    exact hz (by simpa [Sew.IsoInv] using this)
  rw [p.reg.1 _ hz,q.reg.1 _ hz']

include p q in
theorem restore (h : bare K d = bare J e) (a : Iso (frame (S.disk hm)) (frame (T.disk hn)))
    (ha : a.dart x = y) : ∃ u : Iso (frame K) (frame J), u.dart d = e := by
  have g (z) : (p.del.expansion hm).gap z ↔ (q.del.expansion hn).gap (a.dart z) := by
    rw [p.del.gap_iff,q.del.gap_iff]
    have hf : (S.disk hm).face z = none ↔ (T.disk hn).face (a.dart z) = none := by
      refine ⟨fun f => (a.face_eq (f.trans p.root.symm)).trans (ha ▸ q.root : (T.disk hn).face (a.dart x) = none),?_⟩
      intro f
      have := (Sew.IsoInv a).face_eq (f.trans q.root.symm)
      simpa [Sew.IsoInv,← ha,p.root] using this
    have hs : a.dart ((S.disk hm).next z) = (T.disk hn).next (a.dart z) := a.step _
    have hd := p.degree q h a ha ((S.disk hm).next z)
    rw [hs] at hd
    rw [hf,a.degree_eq,hs]
    change K.degree (K.tail (S.next z).val) = J.degree (J.tail (T.next (a.dart z)).val) at hd
    rw [hd]
  obtain ⟨u,hu⟩ := Expansion.restore (p.del.sites hm) (q.del.sites hn) a g
  refine ⟨u,J.next.injective ?_⟩
  have hp : x.val = K.next d := p.old 0 (by have := p.len; omega)
  have hq : y.val = J.next e := q.old 0 (by have := q.len; omega)
  exact (u.step d).symm.trans ((congrArg u.dart hp.symm).trans
    ((hu x).trans ((congrArg Subtype.val ha).trans hq)))

end After
end Pentagulation.Six.Cover
