import Watson.WatsonDual

/-!
# Recovering a grid from line sums and a smaller grid

An array on n^k words can be recovered from its axis-parallel line sums
and its entries on the (n-1)^k words avoiding zero. Use successively the
lines through points with one, two, ... zero coordinates. This yields a
lower bound for partitions by simple counting over the field of order 3.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type}

private def zeros (x : Word m d) := Finset.univ.filter fun i => x i = 0

private lemma recover (f : Word m d → ZMod 3)
    (small : ∀ x, (∀ i, x i ≠ 0) → f x = 0)
    (lines : ∀ r : Row m d, (∑ y, if extendsRow r y then f y else 0) = 0) :
    ∀ x, f x = 0 := by
  intro x
  induction x using WellFounded.induction
    (measure (fun x : Word m d => (zeros x).card)).wf with
  | h x ih =>
    by_cases hx : ∀ i, x i ≠ 0
    · exact small x hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    let r : Row m d := (i,fun j => x (i.succAbove j))
    have hr : extendsRow r x := fun _ => rfl
    have hf := lines r
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)] at hf
    · simpa [hr] using hf
    intro y _ hne
    by_cases hy : extendsRow r y
    · rw [ite_eq_left hy]
      have off : line y x i := by
        intro j hj
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
        exact hy l
      have hni : y i ≠ 0 := by
        intro h
        apply hne
        funext j
        by_cases hj : j = i
        · subst j
          exact h.trans hi.symm
        · exact off j hj
      apply ih y
      change (zeros y).card < (zeros x).card
      apply Finset.card_lt_card
      constructor
      · intro j hj
        have hz := (Finset.mem_filter.mp hj).2
        have hn : j ≠ i := fun he => hni (he ▸ hz)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (off j hn).symm.trans hz⟩
      · intro h
        exact hni (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))).2
    · exact ite_eq_right hy

private lemma line_sums [Fintype Q] (R : Q → Row m d → Prop)
    (D : Q → Word m d → ZMod 3)
    (hD : ∀ r x, (∑ q, if R q r then D q x else 0) = if extendsRow r x then -1 else 0)
    (f : Word m d → ZMod 3) (h : ∀ q, (∑ x, D q x * f x) = 0) (r : Row m d) :
    (∑ x, if extendsRow r x then f x else 0) = 0 := by
  apply neg_eq_zero.mp
  rw [← Finset.sum_neg_distrib]
  calc
    _ = ∑ x, (∑ q, if R q r then D q x else 0) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hD]
      by_cases hx : extendsRow r x <;> simp [hx]
    _ = ∑ q, ∑ x, (if R q r then D q x else 0) * f x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq : R q r <;> simp [hq,h]

/-- In particular, for fixed n the layer's partition number is
asymptotic to n^k, even though covers use only (n-1) n^(k-1) pieces. -/
theorem recovery_bound (m d : ℕ) (hd : 2 ≤ d) :
    (d+1)^(m+1) ≤ binaryRank (layer m d) + d^(m+1) := by
  obtain ⟨Q,fi,R,C,hc,p⟩ := rank_attained (layer m d)
  obtain ⟨D,hD⟩ := dual_factor hd p
  let S := {a : Fin (d+1) // a ≠ 0}
  let encode (f : Word m d → ZMod 3) :
      (Q → ZMod 3) × ((Fin (m+1) → S) → ZMod 3) :=
    (fun q => ∑ x, D q x * f x, fun y => f (fun i => (y i).val))
  have inj : Function.Injective encode := by
    intro f g he
    let w : Word m d → ZMod 3 := fun x => f x - g x
    have hs (x : Word m d) (hx : ∀ i, x i ≠ 0) : w x = 0 :=
      sub_eq_zero.mpr (congrFun (congrArg Prod.snd he) (fun i => ⟨x i,hx i⟩))
    have hm (q : Q) : (∑ x, D q x * w x) = 0 := by
      simp only [w,mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun (congrArg Prod.fst he) q)
    funext x
    exact sub_eq_zero.mp (recover w hs (line_sums R D hD w hm) x)
  have bound := card_le_of_injective encode inj
  have cs : card S = d := by
    unfold S
    rw [card_subtype_compl (fun a => a = 0),card_subtype_eq,card_fin]
    omega
  simp only [Word,card_prod,card_fun,ZMod.card,cs,card_fin,← pow_add] at bound
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp bound).trans
    (Nat.add_le_add_right hc _)

#print axioms recovery_bound
end Watson.Cover
