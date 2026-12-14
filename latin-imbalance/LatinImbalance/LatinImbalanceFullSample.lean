import LatinImbalance.LatinImbalanceFullStatement

/-! # Independent finite sampling and the error of a rank -/

namespace LatinImbalanceFull
open Finset Function
open scoped BigOperators

variable {m n : ℕ} [NeZero m]

/-- Exchanging an external draw with the draw at one index preserves the uniform law. -/
lemma refresh (x : Fin n) (f : (Fin n → Fin m) → ℝ) :
    (𝔼 s, f s) = 𝔼 a, 𝔼 s, f (update s x a) := by
  let g : Fin m × (Fin n → Fin m) → Fin m × (Fin n → Fin m) :=
    fun z => (z.2 x, update z.2 x z.1)
  have hg : Involutive g := by
    intro z
    ext j
    · simp [g]
    · by_cases hj : j = x
      · subst j; simp [g]
      · simp [g, update_of_ne hj]
  have e := Fintype.expect_equiv (hg.toPerm) (fun z => f z.2)
    (fun z => f (update z.2 x z.1)) (fun z => congrArg (fun w => f w.2) (hg z).symm)
  rw [← univ_product_univ, expect_product, expect_product] at e
  simp only [expect_const univ_nonempty] at e
  exact e

lemma oneDraw (x : Fin n) (f : Fin m → ℝ) :
    (𝔼 s : Fin n → Fin m, f (s x)) = 𝔼 a, f a := by
  rw [refresh x]
  simp only [update_self, expect_const univ_nonempty]

lemma twoDraw (x y : Fin n) (hne : x ≠ y) (f : Fin m → Fin m → ℝ) :
    (𝔼 s : Fin n → Fin m, f (s x) (s y)) = 𝔼 a, 𝔼 b, f a b := by
  rw [refresh x]
  simp only [update_self, update_of_ne hne.symm]
  exact expect_congr rfl fun a _ => oneDraw y (f a)

private lemma centered (f : Fin m → ℝ) (hf : ∀ a, f a = 0 ∨ f a = 1) :
    (𝔼 a, (f a - 𝔼 b, f b)^2) ≤ 1/4 := by
  let p := 𝔼 b, f b
  have hi (a : Fin m) : (f a - p)^2 = f a * (1 - 2*p) + p^2 := by
    rcases hf a with h|h <;> rw [h] <;> ring
  change (𝔼 a, (f a - p)^2) ≤ 1/4
  simp_rw [hi, expect_add_distrib, ← expect_mul, expect_const univ_nonempty]
  change p * _ + _ ≤ _
  nlinarith [sq_nonneg (p - 1/2)]

private lemma fluctuation (f : Fin n → Fin m → ℝ) (hf : ∀ j a, f j a = 0 ∨ f j a = 1) :
    (𝔼 s : Fin n → Fin m, |(∑ j, f j (s j)) - ∑ j, 𝔼 a, f j a|) ≤ Real.sqrt n / 2 := by
  let z (j : Fin n) (a : Fin m) := f j a - 𝔼 b, f j b
  have hz (j : Fin n) : (𝔼 a, z j a) = 0 := by
    simp [z, expect_sub_distrib, expect_const univ_nonempty]
  have cross (i j : Fin n) :
      (𝔼 s : Fin n → Fin m, z i (s i) * z j (s j)) ≤ if i = j then 1/4 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, oneDraw i (fun a => z i a * z i a)]
      simp only [← sq]
      exact centered _ (hf i)
    rw [ite_eq_right hij, twoDraw i j hij (fun a b => z i a * z j b)]
    simp only [← mul_expect, hz, mul_zero, expect_const_zero, le_refl]
  let T (s : Fin n → Fin m) := ∑ j, z j (s j)
  have var : (𝔼 s, T s ^ 2) ≤ (n : ℝ) / 4 := by
    simp only [T, sq, sum_mul, mul_sum, expect_sum_comm]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => cross j i) ?_
    simp
    linarith
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun s => |T s|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, expect_const univ_nonempty] at cs
  simp only [← sum_sub_distrib]
  change (𝔼 s, |T s|) ≤ _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]

/-- Break ties by the sample index. -/
private def before (f : Fin n → Fin m) (y x : Fin n) : Prop :=
  f y < f x ∨ (f y = f x ∧ y < x)

private instance (f : Fin n → Fin m) (y x : Fin n) : Decidable (before f y x) := by
  unfold before; infer_instance

private def predSet (f : Fin n → Fin m) (x : Fin n) := univ.filter fun y => before f y x

private def number (f : Fin n → Fin m) (x : Fin n) : Fin n :=
  ⟨#(predSet f x), by
    refine lt_of_lt_of_eq ?_ (card_fin n)
    apply card_lt_card
    exact ⟨subset_univ _, fun h => by
      have he : before f x x := (mem_filter.mp (h (mem_univ x))).2
      simp [before] at he⟩⟩

omit [NeZero m] in
private lemma number_lt (f : Fin n → Fin m) (x y : Fin n) (h : before f x y) :
    number f x < number f y := by
  change #(predSet f x) < #(predSet f y)
  apply card_lt_card
  constructor
  · intro z hz
    have hz' : before f z x := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold before at hz' ⊢
    unfold before at h
    omega
  · intro h'
    have hxx := h' (show x ∈ predSet f y from mem_filter.mpr ⟨mem_univ _, h⟩)
    have he : before f x x := (mem_filter.mp hxx).2
    simp [before] at he

noncomputable def ranking (f : Fin n → Fin m) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (number f) (Finite.injective_iff_bijective.mp (by
    intro x y h
    by_contra hne
    have hor : before f x y ∨ before f y x := by unfold before; omega
    exact hor.elim (fun l => (number_lt f x y l).ne h) (fun l => (number_lt f y x l).ne h.symm)))

private def trial (p : Equiv.Perm (Fin m)) (x : Fin n) (a : Fin m) (j : Fin n) (b : Fin m) :
    ℝ := if p b < p a ∨ (p b = p a ∧ j < x) then 1 else 0

private lemma trial_mean (p : Equiv.Perm (Fin m)) (x : Fin n) (a : Fin m) (j : Fin n) :
    |(𝔼 b, trial p x a j b) - ((p a).val + (1/2 : ℝ)) / m| ≤ 1 / (2 * (m : ℝ)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have eq := Fintype.expect_equiv p (trial p x a j)
    (fun b => if b < p a ∨ (b = p a ∧ j < x) then (1 : ℝ) else 0) (fun _ => rfl)
  rw [eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div, abs_div, abs_of_pos hm]
  by_cases hj : j < x
  · have e : univ.filter (fun b => b < p a ∨ (b = p a ∧ j < x)) = Iic (p a) := by
      ext b; simp [hj, le_iff_lt_or_eq]
    rw [sum_boole, e, Fin.card_Iic]; push_cast
    field_simp
    ring_nf
    norm_num
  · have e : univ.filter (fun b => b < p a ∨ (b = p a ∧ j < x)) = Iio (p a) := by
      ext b; simp [hj]
    rw [sum_boole, e, Fin.card_Iio]
    field_simp
    ring_nf
    norm_num

omit [NeZero m] in
private lemma rank_error (p : Equiv.Perm (Fin m)) (x : Fin n) (a : Fin m) (s : Fin n → Fin m) :
    |((ranking (p ∘ update s x a) x).val : ℝ) - ∑ j, trial p x a j (s j)| ≤ 1 := by
  have e : ((ranking (p ∘ update s x a) x).val : ℝ) =
      ∑ j, trial p x a j (update s x a j) := by
    change (#(predSet (p ∘ update s x a) x) : ℝ) = _
    simp only [predSet, before, comp_apply, update_self, trial, sum_boole]
  rw [e, ← sum_sub_distrib, sum_eq_single x]
  · simp only [update_self, trial]
    split_ifs <;> norm_num
  · intro j _ hj; rw [update_of_ne hj, sub_self]
  · simp

lemma rank_bound (p : Equiv.Perm (Fin m)) (x : Fin n) :
    (𝔼 s : Fin n → Fin m, |((ranking (p ∘ s) x).val : ℝ) -
        n * (((p (s x)).val + (1/2 : ℝ)) / m)|) ≤
      Real.sqrt n / 2 + 1 + n * (1 / (2 * (m : ℝ))) := by
  rw [refresh x]
  apply expect_le univ_nonempty
  intro a _
  simp only [update_self]
  let f := trial p x a
  let c := ((p a).val + (1/2 : ℝ)) / m
  have hf : ∀ j b, f j b = 0 ∨ f j b = 1 := by
    intro j b; unfold f trial; split <;> simp
  have hmean : |(∑ j, 𝔼 b, f j b) - n * c| ≤ n * (1 / (2 * (m : ℝ))) := by
    have he : (∑ _j : Fin n, c) = n * c := by simp
    rw [← he, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [f, c] using sum_le_sum (s := univ) (fun j _ => trial_mean p x a j)
  refine le_trans (b := 𝔼 s : Fin n → Fin m,
    (|(∑ j, f j (s j)) - ∑ j, 𝔼 b, f j b| + 1 + n * (1 / (2 * (m : ℝ))))) ?_ ?_
  · apply expect_le_expect
    intro s _
    have h₁ := rank_error p x a s
    have h₂ := abs_sub_le ((ranking (p ∘ update s x a) x).val : ℝ)
       (∑ j, f j (s j)) (n*c)
    have h₃ := abs_sub_le (∑ j, f j (s j)) (∑ j, 𝔼 b, f j b) (n*c)
    dsimp only [f, c] at *
    linarith
  · rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty,
        expect_const univ_nonempty]
    linarith [fluctuation f hf]

end LatinImbalanceFull
