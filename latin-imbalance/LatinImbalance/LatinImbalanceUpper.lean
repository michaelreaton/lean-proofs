import LatinImbalance.LatinImbalanceConstruction

/-!
# Latin rectangles: the upper bound `B k n ≤ 6 n³` for `n ≥ k (k⁵ + k)`

Sum the pair estimate `core_dist` over all ordered pairs of core symbols. The gcd weights
average to `(4/3) M³ (Φ a + Φ b) ≤ (16/3) M³` (`sum_Wt_le`, `exists_split`), the rounding
costs `4 M³` and moving the target from `M k/3` to `t` costs `M² n/3`. Pairs that meet the `r`
cyclic tail symbols cost at most `k n` each and there are fewer than `2 n r` of them, with
`k r ≤ n`. Altogether `2 I ≤ (35/3) n³`.
-/

namespace LatinImbalance

open Finset

/-- Every distance of a `PosRect` lies in `[0, k n]`. -/
lemma PosRect.dist_bounds {k n : ℕ} {α : Type*} [Fintype α] (R : PosRect k n α) (x y : α) :
    0 ≤ R.dist x y ∧ R.dist x y ≤ k * n := by
  unfold PosRect.dist
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  calc ∑ i : Fin k, |((R.pos i x : ℕ) : ℚ) - ((R.pos i y : ℕ) : ℚ)| ≤ ∑ _i : Fin k, (n : ℚ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ((R.pos i x : ℕ) : ℚ) < n := by exact_mod_cast R.lt i x
        have h2 : ((R.pos i y : ℕ) : ℚ) < n := by exact_mod_cast R.lt i y
        have h3 : (0 : ℚ) ≤ R.pos i x := by positivity
        have h4 : (0 : ℚ) ≤ R.pos i y := by positivity
        rw [abs_le]; constructor <;> linarith
    _ = k * n := by simp

lemma PosRect.abs_dist_sub_target_le {k n : ℕ} {α : Type*} [Fintype α] (R : PosRect k n α)
    (hn : 1 ≤ n) (x y : α) : |R.dist x y - target k n| ≤ k * n := by
  obtain ⟨h0, h1⟩ := R.dist_bounds x y
  have ht0 : 0 ≤ target k n := by unfold target; positivity
  have ht1 : target k n ≤ k * n := by
    unfold target
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℚ) ≤ k := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- The trivial bound `2 I ≤ k n³` for a `PosRect` relabelled as a Latin rectangle. -/
lemma two_mul_imbalance_le_trivial {k n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (R : PosRect k n α) (hcard : Fintype.card α = n) (hn : 1 ≤ n) :
    ∃ L : LatinRect k n, 2 * L.imbalance ≤ k * (n : ℚ) ^ 3 := by
  obtain ⟨L, hL⟩ := R.exists_latinRect hcard
  refine ⟨L, ?_⟩
  rw [hL]
  calc ∑ x : α, ∑ y : α, (if x ≠ y then |R.dist x y - target k n| else 0)
      ≤ ∑ _x : α, ∑ _y : α, ((k : ℚ) * n) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact R.abs_dist_sub_target_le hn x y
        · positivity
    _ = k * (n : ℚ) ^ 3 := by simp [hcard]; ring

namespace Params

variable (P : Params)

lemma rect_dist_inl (x y : P.Core) :
    P.rect.dist (Sum.inl x) (Sum.inl y) = ((P.dZ x y : ℤ) : ℚ) := by
  unfold PosRect.dist dZ
  rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

lemma sum_core_fst (f : ℕ → ℚ) :
    ∑ x : P.Core, f x.1.val = (P.Qa : ℚ) * ∑ s ∈ range P.a, f s := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun s => f s)]
  unfold Qa; push_cast; ring

lemma sum_core_sb (f : ℕ → ℚ) :
    ∑ x : P.Core, f x.2.2.1.val = (P.Qb : ℚ) * ∑ s ∈ range P.b, f s := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun s => f s)]
  unfold Qb; push_cast; ring

/-- The sum over ordered pairs of core symbols. -/
theorem core_sum (hrn : P.k * (P.r + 1) ≤ P.n) :
    ∑ x : P.Core, ∑ y : P.Core, |((P.dZ x y : ℤ) : ℚ) - target P.k P.n| ≤
      (P.M : ℚ) ^ 2 * (4 * P.M + P.n / 3) + 4 / 3 * (P.M : ℚ) ^ 3 * (Phi P.a + Phi P.b) := by
  have hn : (P.n : ℚ) = P.M + P.r := by unfold n; push_cast; ring
  have hrnq : (P.k : ℚ) * (P.r + 1) ≤ P.n := by exact_mod_cast hrn
  -- the per-pair bound
  have pair : ∀ x y : P.Core, |((P.dZ x y : ℤ) : ℚ) - target P.k P.n| ≤
      4 * P.M + P.n / 3 + (P.Qa : ℚ) / 6 * ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) +
        (P.Qb : ℚ) / 6 * ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) := by
    intro x y
    have h := P.core_dist x y
    have hq : |(6 : ℚ) * ((P.dZ x y : ℤ) : ℚ) - 2 * (P.M : ℚ) * P.k| ≤
        24 * (P.M : ℚ) + P.Qa * ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) +
          P.Qb * ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [abs_le] at hq ⊢
    unfold target
    rw [hn] at hrnq ⊢
    have hk0 : (0 : ℚ) ≤ P.k := by positivity
    have hr0 : (0 : ℚ) ≤ P.r := by positivity
    constructor <;> nlinarith [hq.1, hq.2]
  -- sum the bound
  have hWa : ∑ x : P.Core, ∑ y : P.Core, ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) ≤
      (P.Qa : ℚ) * P.Qa * (8 * P.a * Gsum P.a) := by
    have e : ∑ x : P.Core, ∑ y : P.Core, ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) =
        (P.Qa : ℚ) * P.Qa * ∑ s ∈ range P.a, ∑ s' ∈ range P.a, ((Wt P.a s s' : ℤ) : ℚ) := by
      have inner : ∀ x : P.Core, ∑ y : P.Core, ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) =
          (P.Qa : ℚ) * ∑ s' ∈ range P.a, ((Wt P.a x.1.val s' : ℤ) : ℚ) :=
        fun x => P.sum_core_fst (fun s' => ((Wt P.a x.1.val s' : ℤ) : ℚ))
      rw [Finset.sum_congr rfl (fun x _ => inner x)]
      have outer := P.sum_core_fst (fun s => (P.Qa : ℚ) * ∑ s' ∈ range P.a, ((Wt P.a s s' : ℤ) : ℚ))
      beta_reduce at outer
      rw [outer, ← Finset.mul_sum]
      ring
    rw [e]
    have := sum_Wt_le P.a
    have hQ : (0 : ℚ) ≤ P.Qa * P.Qa := by positivity
    exact mul_le_mul_of_nonneg_left this hQ
  have hWb : ∑ x : P.Core, ∑ y : P.Core, ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) ≤
      (P.Qb : ℚ) * P.Qb * (8 * P.b * Gsum P.b) := by
    have e : ∑ x : P.Core, ∑ y : P.Core, ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) =
        (P.Qb : ℚ) * P.Qb * ∑ s ∈ range P.b, ∑ s' ∈ range P.b, ((Wt P.b s s' : ℤ) : ℚ) := by
      have inner : ∀ x : P.Core, ∑ y : P.Core, ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) =
          (P.Qb : ℚ) * ∑ s' ∈ range P.b, ((Wt P.b x.2.2.1.val s' : ℤ) : ℚ) :=
        fun x => P.sum_core_sb (fun s' => ((Wt P.b x.2.2.1.val s' : ℤ) : ℚ))
      rw [Finset.sum_congr rfl (fun x _ => inner x)]
      have outer := P.sum_core_sb (fun s => (P.Qb : ℚ) * ∑ s' ∈ range P.b, ((Wt P.b s s' : ℤ) : ℚ))
      beta_reduce at outer
      rw [outer, ← Finset.mul_sum]
      ring
    rw [e]
    have := sum_Wt_le P.b
    have hQ : (0 : ℚ) ≤ P.Qb * P.Qb := by positivity
    exact mul_le_mul_of_nonneg_left this hQ
  calc ∑ x : P.Core, ∑ y : P.Core, |((P.dZ x y : ℤ) : ℚ) - target P.k P.n|
      ≤ ∑ x : P.Core, ∑ y : P.Core, (4 * P.M + P.n / 3 +
          (P.Qa : ℚ) / 6 * ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) +
          (P.Qb : ℚ) / 6 * ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pair x y
    _ = (P.M : ℚ) ^ 2 * (4 * P.M + P.n / 3) +
          (P.Qa : ℚ) / 6 * ∑ x : P.Core, ∑ y : P.Core, ((Wt P.a x.1.val y.1.val : ℤ) : ℚ) +
          (P.Qb : ℚ) / 6 * ∑ x : P.Core, ∑ y : P.Core,
            ((Wt P.b x.2.2.1.val y.2.2.1.val : ℤ) : ℚ) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hc : (Fintype.card P.Core : ℚ) = P.M := by
          simp only [Fintype.card_prod, Fintype.card_fin, M, Nat.cast_mul]
        rw [hc]; ring
    _ ≤ (P.M : ℚ) ^ 2 * (4 * P.M + P.n / 3) +
          (P.Qa : ℚ) / 6 * ((P.Qa : ℚ) * P.Qa * (8 * P.a * Gsum P.a)) +
          (P.Qb : ℚ) / 6 * ((P.Qb : ℚ) * P.Qb * (8 * P.b * Gsum P.b)) := by
        have h6a : (0 : ℚ) ≤ P.Qa / 6 := by positivity
        have h6b : (0 : ℚ) ≤ P.Qb / 6 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hWa h6a, mul_le_mul_of_nonneg_left hWb h6b]
    _ = (P.M : ℚ) ^ 2 * (4 * P.M + P.n / 3) + 4 / 3 * (P.M : ℚ) ^ 3 * (Phi P.a + Phi P.b) := by
        have hMa : (P.M : ℚ) = P.a * P.Qa := by exact_mod_cast P.M_eq_a
        have hMb : (P.M : ℚ) = P.b * P.Qb := by exact_mod_cast P.M_eq_b
        have ha : (P.a : ℚ) ≠ 0 := by exact_mod_cast P.ha.ne'
        have hb : (P.b : ℚ) ≠ 0 := by exact_mod_cast P.hb.ne'
        have e1 : (P.Qa : ℚ) / 6 * ((P.Qa : ℚ) * P.Qa * (8 * P.a * Gsum P.a)) =
            4 / 3 * (P.M : ℚ) ^ 3 * Phi P.a := by
          unfold Phi; rw [hMa]; field_simp; ring
        have e2 : (P.Qb : ℚ) / 6 * ((P.Qb : ℚ) * P.Qb * (8 * P.b * Gsum P.b)) =
            4 / 3 * (P.M : ℚ) ^ 3 * Phi P.b := by
          unfold Phi; rw [hMb]; field_simp; ring
        rw [e1, e2]; ring

/-- The upper bound for the construction. -/
theorem upper (hrn : P.k * (P.r + 1) ≤ P.n) (hphi : Phi P.a + Phi P.b ≤ 4) :
    ∃ L : LatinRect P.k P.n, L.imbalance ≤ 35 / 6 * (P.n : ℚ) ^ 3 := by
  classical
  obtain ⟨L, hL⟩ := P.rect.exists_latinRect P.card_symbols
  refine ⟨L, ?_⟩
  have hn1 : 1 ≤ P.n := by unfold n; have := P.hr; have := P.hkpos; omega
  have hb := P.rect.abs_dist_sub_target_le hn1
  set g : P.Core ⊕ Fin P.r → P.Core ⊕ Fin P.r → ℚ :=
    fun x y => if x ≠ y then |P.rect.dist x y - target P.k P.n| else 0 with hg
  have hg_le : ∀ x y, g x y ≤ P.k * P.n := by
    intro x y; simp only [hg]; split_ifs
    · exact hb x y
    · positivity
  have hg_core : ∀ x y : P.Core, g (Sum.inl x) (Sum.inl y) ≤
      |((P.dZ x y : ℤ) : ℚ) - target P.k P.n| := by
    intro x y; simp only [hg]; split_ifs
    · rw [P.rect_dist_inl]
    · positivity
  have hsum : ∑ x, ∑ y, g x y ≤
      ∑ x : P.Core, ∑ y : P.Core, |((P.dZ x y : ℤ) : ℚ) - target P.k P.n| +
        (2 * P.M * P.r + P.r * P.r) * (P.k * P.n) := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type]
    have h1 : ∑ x : P.Core, ∑ y : P.Core, g (Sum.inl x) (Sum.inl y) ≤
        ∑ x : P.Core, ∑ y : P.Core, |((P.dZ x y : ℤ) : ℚ) - target P.k P.n| :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hg_core x y
    have h2 : ∑ x : P.Core, ∑ u : Fin P.r, g (Sum.inl x) (Sum.inr u) ≤
        ∑ _x : P.Core, ∑ _u : Fin P.r, ((P.k : ℚ) * P.n) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => hg_le _ _
    have h3 : ∑ u : Fin P.r, ∑ x : P.Core, g (Sum.inr u) (Sum.inl x) ≤
        ∑ _u : Fin P.r, ∑ _x : P.Core, ((P.k : ℚ) * P.n) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => hg_le _ _
    have h4 : ∑ u : Fin P.r, ∑ v : Fin P.r, g (Sum.inr u) (Sum.inr v) ≤
        ∑ _u : Fin P.r, ∑ _v : Fin P.r, ((P.k : ℚ) * P.n) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => hg_le _ _
    have hc : (Fintype.card P.Core : ℚ) = P.M := by
      simp only [Fintype.card_prod, Fintype.card_fin, M, Nat.cast_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc] at h2 h3 h4
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    nlinarith [h1, h2, h3, h4]
  have hcore := P.core_sum hrn
  -- numerical comparison
  have hn : (P.n : ℚ) = P.M + P.r := by unfold n; push_cast; ring
  have hM0 : (0 : ℚ) ≤ P.M := by positivity
  have hr0 : (0 : ℚ) ≤ P.r := by positivity
  have hk0 : (0 : ℚ) ≤ P.k := by positivity
  have hkr : (P.k : ℚ) * P.r ≤ P.n := by
    have : (P.k : ℚ) * (P.r + 1) ≤ P.n := by exact_mod_cast hrn
    nlinarith
  have hMn : (P.M : ℚ) ≤ P.n := by rw [hn]; linarith
  have hn0 : (0 : ℚ) ≤ P.n := by positivity
  have hphi0 : 0 ≤ Phi P.a + Phi P.b := by unfold Phi; positivity
  have t1 : (P.M : ℚ) ^ 2 * (4 * P.M + P.n / 3) ≤ (P.n : ℚ) ^ 2 * (4 * P.n + P.n / 3) := by
    have := pow_le_pow_left₀ hM0 hMn 2
    have h2 : 4 * (P.M : ℚ) + P.n / 3 ≤ 4 * P.n + P.n / 3 := by linarith
    exact mul_le_mul this h2 (by positivity) (by positivity)
  have t2 : 4 / 3 * (P.M : ℚ) ^ 3 * (Phi P.a + Phi P.b) ≤ 4 / 3 * (P.n : ℚ) ^ 3 * 4 := by
    have := pow_le_pow_left₀ hM0 hMn 3
    have h3 : 4 / 3 * (P.M : ℚ) ^ 3 ≤ 4 / 3 * (P.n : ℚ) ^ 3 := by linarith
    exact mul_le_mul h3 hphi (by positivity) (by positivity)
  have t3 : (2 * (P.M : ℚ) * P.r + P.r * P.r) * (P.k * P.n) ≤ 2 * (P.n : ℚ) ^ 3 := by
    have e : (2 * (P.M : ℚ) * P.r + P.r * P.r) * (P.k * P.n) = (2 * P.M + P.r) * (P.k * P.r) * P.n := by
      ring
    rw [e]
    have h1 : 2 * (P.M : ℚ) + P.r ≤ 2 * P.n := by rw [hn]; linarith
    calc (2 * (P.M : ℚ) + P.r) * (P.k * P.r) * P.n ≤ (2 * P.n) * P.n * P.n := by
          apply mul_le_mul_of_nonneg_right _ hn0
          exact mul_le_mul h1 hkr (by positivity) (by positivity)
      _ = 2 * (P.n : ℚ) ^ 3 := by ring
  have : 2 * L.imbalance ≤ 35 / 3 * (P.n : ℚ) ^ 3 := by
    rw [hL]
    calc ∑ x, ∑ y, (if x ≠ y then |P.rect.dist x y - target P.k P.n| else 0) = ∑ x, ∑ y, g x y := rfl
      _ ≤ _ := hsum
      _ ≤ 35 / 3 * (P.n : ℚ) ^ 3 := by nlinarith [hcore, t1, t2, t3]
  linarith

end Params

/-- The finite upper bound. -/
theorem upper_bound (k n : ℕ) (hk : 1 ≤ k) (hn : k * (k ^ 5 + k) ≤ n) :
    ∃ L : LatinRect k n, L.imbalance ≤ 6 * (n : ℚ) ^ 3 := by
  classical
  have hn1 : 1 ≤ n := by
    have : 0 < k * (k ^ 5 + k) := by positivity
    omega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- one row: the cyclic rectangle and the trivial bound
    obtain rfl : k = 1 := by omega
    obtain ⟨L, hL⟩ := two_mul_imbalance_le_trivial (cyclicPos 1 n (by omega)) (by simp) hn1
    refine ⟨L, ?_⟩
    have : (0 : ℚ) ≤ (n : ℚ) ^ 3 := by positivity
    push_cast at hL
    linarith
  · obtain ⟨a, ha, hak, hphi⟩ := exists_split k hk2
    generalize hb : k - a = b at hphi
    have hb0 : 0 < b := by omega
    have hab : a + b = k := by omega
    generalize hN : k * a * a * b * b = N
    have hN0 : 0 < N := by rw [← hN]; positivity
    have hNk : N ≤ k ^ 5 := by
      have h1 : a ≤ k := by omega
      have h2 : b ≤ k := by omega
      calc N = k * (a * a) * (b * b) := by rw [← hN]; ring
        _ ≤ k * (k * k) * (k * k) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1 h1)) (Nat.mul_le_mul h2 h2)
        _ = k ^ 5 := by ring
    have hk6 : k * N + k * k ≤ n := by
      calc k * N + k * k ≤ k * k ^ 5 + k * k := by
            have := Nat.mul_le_mul_left k hNk; omega
        _ = k * (k ^ 5 + k) := by ring
        _ ≤ n := hn
    generalize hq : (n - k) / N = q
    have hq0 : 0 < q := by
      rw [← hq]
      apply Nat.div_pos _ hN0
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    have hqN : q * N ≤ n - k := by rw [← hq]; exact Nat.div_mul_le_self (n - k) N
    have hqN' : n - k < q * N + N := by rw [← hq]; exact Nat.lt_div_mul_add hN0
    have hkn : k ≤ n := by
      have : k ≤ k * (k ^ 5 + k) := Nat.le_mul_of_pos_right k (by positivity)
      omega
    generalize hM : q * N = M at hqN hqN'
    generalize hr : n - M = r
    have hrk : k ≤ r := by omega
    have hrN : r + 1 ≤ N + k := by omega
    let P : Params := ⟨a, b, k, q, r, ha, hb0, hab, hq0, hrk⟩
    have hPM : P.M = M := by
      show a * (a * (b * (b * (k * q)))) = M
      rw [← hM, ← hN]; ring
    have hPn : P.n = n := by
      show P.M + r = n
      rw [hPM]; omega
    have hrn : P.k * (P.r + 1) ≤ P.n := by
      rw [hPn]
      show k * (r + 1) ≤ n
      calc k * (r + 1) ≤ k * (N + k) := Nat.mul_le_mul_left k hrN
        _ = k * N + k * k := by ring
        _ ≤ n := hk6
    obtain ⟨L, hL⟩ := P.upper hrn hphi
    have key : ∀ m : ℕ, P.n = m → ∃ L : LatinRect k m, L.imbalance ≤ 6 * (m : ℚ) ^ 3 := by
      rintro m rfl
      refine ⟨L, le_trans hL ?_⟩
      have : (0 : ℚ) ≤ (P.n : ℚ) ^ 3 := by positivity
      linarith
    exact key n hPn

end LatinImbalance
