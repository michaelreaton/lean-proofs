import Pentagulation.PentagulationSixCoverDelete

/-!
# Recover the deleted edges from the degrees on the child boundary
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {m : ℕ} {C : K.Fence m} {S : C.Side} {v : V}

theorem no_return [DecidableEq V] [DecidableEq F] (reg : K.Regular)
    (len : 3 ≤ K.boundaryLength) (d : D) : K.next (K.reverse d) ≠ d := by
  intro he
  have hu : 2 ≤ K.degree (K.tail d) := by
    by_cases h : K.OnBoundary (K.tail d)
    · obtain ⟨x,hx,hf⟩ := h
      rw [← hx]
      exact degree_ge_two_of_outer hf len
    · rw [reg.1 _ h]; decide
  have hl : K.degree (K.tail d) ≤ 1 := by
    apply Finset.card_le_one.mpr
    have hd (y) (hy : K.tail y = K.tail d) : y = d := by
      obtain ⟨k,rfl⟩ := K.vertex_orbit d y hy.symm
      exact Function.iterate_fixed (show (K.next ∘ K.reverse) d = d from he) k
    intro x hx y hy
    exact (hd x (mem_filter.mp hx).2).trans (hd y (mem_filter.mp hy).2).symm
  omega

namespace Deletes
variable (t : Deletes S v) (hm : 3 ≤ m)
include t

theorem gap_iff [DecidableEq V] (x : S.Darts) :
    (t.expansion hm).gap x ↔ (S.disk hm).face x = none ∧
      (S.disk hm).degree ((S.disk hm).tail ((S.disk hm).next x)) <
        K.degree (K.tail (S.next x).val) := by
  have ht : K.tail (S.next x).val = K.tail (K.reverse x.val) :=
    congrArg Subtype.val (S.facial_step x)
  change _ ↔ S.face x = none ∧ (S.disk hm).degree (S.tail (S.next x)) < _
  rw [Fence.Side.disk_degree_filter]
  let A := univ.filter fun d => K.tail d = K.tail (S.next x).val ∧ S.keeps d
  let B := univ.filter fun d => K.tail d = K.tail (S.next x).val
  change K.tail (K.reverse (K.next x.val)) = v ↔ S.face x = none ∧ A.card < B.card
  have hs : A ⊆ B := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  constructor
  · intro h
    refine ⟨t.out_outer _ h,card_lt_card ⟨hs,fun he => ?_⟩⟩
    have hx : K.next x.val ∈ B := mem_filter.mpr ⟨mem_univ _,(K.facial_step _).trans ht.symm⟩
    exact ((t.kept _).mp (mem_filter.mp (he hx)).2.2).2 h
  · rintro ⟨ho,hl⟩
    obtain ⟨d,hb,ha⟩ := exists_mem_notMem_of_card_lt_card hl
    have hd := (mem_filter.mp hb).2
    have hh : K.tail (K.reverse d) = v := by
      by_contra hn
      exact ha (mem_filter.mpr ⟨mem_univ _,hd,(t.kept _).mpr
        ⟨hd.trans_ne (t.off (S.next x)).1, hn⟩⟩)
    let y : S.Darts := ⟨_,t.into d hh⟩
    have hy : K.next y.val = d := K.next.apply_symm_apply d
    have hy' := t.out_outer y (by rw [hy,hh])
    have eq : S.next y = S.next x := by
      apply (S.disk hm).face_simple
      · exact ((S.face_next _).trans hy').trans ((S.face_next _).trans ho).symm
      · apply Subtype.ext
        exact (congrArg Subtype.val (S.facial_step y)).trans
          ((K.facial_step y.val).symm.trans ((congrArg K.tail hy).trans hd))
    rw [← S.next.injective eq,hy,hh]

end Deletes

omit [Fintype D] in
theorem Expansion.restore {E L R U W : Type} {A : Frame D} {B : Frame L}
    {C : Frame E} {H : Frame R} {P : Expansion A B} {Q : Expansion C H}
    {u : D → U} {w : E → W} (s : P.Sites u) (t : Q.Sites w) (e : Iso B H)
    (g : ∀ x, P.gap x ↔ Q.gap (e.dart x)) :
    ∃ f : Iso A C, ∀ x, f.dart (P.i x) = Q.i (e.dart x) := by
  obtain ⟨f,h⟩ := P.extend Q e
  obtain ⟨r,k⟩ := Q.extend P (Sew.IsoInv e)
  have hi : Function.LeftInverse r f := by
    intro d
    rcases P.cover d with ⟨x,rfl⟩ | ⟨x,hx,rfl | rfl⟩
    · rw [h.kept,k.kept]; simp [Sew.IsoInv]
    · change r (f (P.out x)) = P.out x
      rw [h.out x hx,k.out _ ((g x).mp hx)]; simp [Sew.IsoInv]
    · change r (f (P.back x)) = P.back x
      rw [h.back x hx,k.back _ ((g x).mp hx)]; simp [Sew.IsoInv]
  exact ⟨⟨Equiv.ofBijective f ⟨hi.injective,h.surjective g⟩,
    h.reverse,h.complete g s t⟩,h.kept⟩

end Pentagulation.Six.Cover
