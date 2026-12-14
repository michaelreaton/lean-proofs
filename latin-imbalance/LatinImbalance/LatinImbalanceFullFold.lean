import LatinImbalance.LatinImbalanceFullMain

/-!
# A single folded block at arbitrarily fine resolution

At width qk with k dividing q, use x mod k as the slope and x as
the intercept. The slope survives each translation, so every row
is a permutation. A zero slope is harmless in a relaxed template.
The old integer tent estimate runs over q complete periods.
-/

namespace LatinImbalanceFull
open LatinImbalance Finset
open scoped BigOperators

variable {q k : ℕ}

private lemma weight_scale (q k : ℕ) (s t : ℤ) :
    Wt (q*k) (q*s) (q*t) = (q : ℤ)^2 * Wt k s t := by
  unfold Wt
  rw [Nat.cast_mul, ← mul_add (q : ℤ) s t, ← mul_sub (q : ℤ) s t, mul_left_comm 2 (q : ℤ) s,
    mul_left_comm 2 (q : ℤ) t]
  simp only [Int.gcd_mul_left, Int.natAbs_natCast]
  push_cast
  ring

private def tent (q k x s j : ℕ) : ℤ :=
  Tm (q*k) (((x : ℤ) + j * (q * (s : ℤ))) % (q * (k : ℤ)))

private lemma reduced (hq : 0 < q) (hk : 0 < k) (x y s t : ℕ) :
    |6 * (k : ℤ) * ∑ j ∈ range k, |tent q k x s j - tent q k y t j| -
      2 * q * (k : ℤ)^3| ≤ q * (k : ℤ) * Wt k s t := by
  let f (j : ℕ) := |tent q k x s j - tent q k y t j|
  have per (x s j : ℕ) : tent q k x s (j+k) = tent q k x s j := by
    unfold tent
    rw [Nat.cast_add, show (x : ℤ) + (j + (k : ℤ)) * (q * (s : ℤ)) =
      (x + j * (q * (s : ℤ))) + q * (k : ℤ) * s by ring, Int.add_mul_emod_self_left]
  have hf : ∀ j, f (j+k) = f j := by intro j; unfold f; rw [per, per]
  have h := block_estimate (q*k) (by positivity) x (q * (s : ℤ)) y (q * (t : ℤ))
  rw [weight_scale, Nat.cast_mul] at h
  change |6 * ((q : ℤ)*k) * ∑ j ∈ range (q*k), f j - 2 * ((q : ℤ)*k)^3| ≤ _ at h
  rw [sum_periodic f k hf q, show 6 * ((q : ℤ)*k) * (q * ∑ j ∈ range k, f j) -
      2 * ((q : ℤ)*k)^3 = (q : ℤ)^2 *
      (6 * k * ∑ j ∈ range k, f j - 2 * q * (k : ℤ)^3) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg (q : ℤ))] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (q : ℤ)^2)
  exact h.trans_eq (by ring)

private def position (q k j x : ℕ) :=
  Rf (q*k) ((x + j * (q * (x % k))) % (q*k))

private lemma pos_inj (hq : 0 < q) (hk : 0 < k) (hd : k ∣ q) (j : ℕ)
    {x y : ℕ} (hx : x < q*k) (hy : y < q*k) (h : position q k j x = position q k j y) :
    x = y := by
  have hm := Nat.mul_pos hq hk
  have e := Rf_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h
  have slope (z : ℕ) : (z + j * (q * (z % k))) % (q*k) % k = z % k := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _), add_zero,
      Nat.mod_mod]
  have hs : x % k = y % k := (slope x).symm.trans ((congrArg (· % k) e).trans (slope y))
  rw [hs] at e
  have e' : x % (q*k) = y % (q*k) := Nat.ModEq.add_right_cancel' _ e
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e'

private noncomputable def folded (hq : 0 < q) (hk : 0 < k) (hd : k ∣ q)
    (i : Fin k) : Equiv.Perm (Fin (q*k)) :=
  Equiv.ofBijective (fun x => ⟨position q k i x, Rf_lt (Nat.mod_lt _ (Nat.mul_pos hq hk))⟩)
    (Finite.injective_iff_bijective.mp fun x y h =>
      Fin.ext (pos_inj hq hk hd i x.isLt y.isLt (congrArg Fin.val h)))

private lemma pos_bounds (hq : 0 < q) (hk : 0 < k) (x j : ℕ) :
    tent q k x (x%k) j - 1 ≤ position q k j x ∧
      (position q k j x : ℤ) ≤ tent q k x (x%k) j := by
  have h := Rf_Tm (Nat.mod_lt (x + j * (q * (x % k))) (Nat.mul_pos hq hk))
  unfold position tent
  push_cast at h ⊢
  exact h

private def rowsum (q k x y : ℕ) : ℤ :=
  ∑ j ∈ range k, |(position q k j x : ℤ) - position q k j y|

private lemma pos_error (hq : 0 < q) (hk : 0 < k) (x y : ℕ) :
    |rowsum q k x y - (∑ j ∈ range k, |tent q k x (x%k) j - tent q k y (y%k) j|)| ≤ k := by
  unfold rowsum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range k, (1 : ℤ) := by
      apply sum_le_sum
      intro j _
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [abs_le]
      have := pos_bounds hq hk x j
      have := pos_bounds hq hk y j
      omega
    _ = _ := by simp

private lemma integer_bound (hq : 0 < q) (hk : 0 < k) (x y : ℕ) :
    |6 * (k : ℤ) * rowsum q k x y - 2 * q * (k : ℤ)^3| ≤
      6 * (k : ℤ)^2 + q * (k : ℤ) * Wt k (x%k : ℕ) (y%k : ℕ) := by
  have hr := reduced hq hk x y (x%k) (y%k)
  have he := pos_error hq hk x y
  rw [abs_le] at hr he ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left he.1 (Int.natCast_nonneg k),
    mul_le_mul_of_nonneg_left he.2 (Int.natCast_nonneg k)]

private lemma point_estimate (hq : 0 < q) (hk : 0 < k) (hd : k ∣ q)
    (x y : Fin (q*k)) :
    deviation (points (folded hq hk hd) x) (points (folded hq hk hd) y) ≤
      1 / (q : ℝ) + (Wt k (x.val%k : ℕ) (y.val%k : ℕ) : ℝ) / (6 * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (∑ i, |points (folded hq hk hd) x i - points (folded hq hk hd) y i|) =
      (rowsum q k x y : ℝ) / ((q : ℝ)*k) := by
    unfold rowsum points
    rw [← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    have ha : |(q : ℝ)*k| = (q : ℝ)*k := abs_of_pos (by positivity)
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, ha]
    rfl
  have h : |6 * (k : ℝ) * rowsum q k x y - 2 * q * (k : ℝ)^3| ≤
      6 * (k : ℝ)^2 + q * (k : ℝ) * Wt k (x.val%k : ℕ) (y.val%k : ℕ) := by
    exact_mod_cast integer_bound hq hk x y
  unfold deviation
  rw [e]
  rw [abs_le] at h ⊢
  constructor <;> field_simp <;> apply le_of_mul_le_mul_left _ hk' <;> linarith

private lemma slope_sum (q k : ℕ) (f : ℕ → ℤ) :
    ∑ x : Fin (q*k), f (x.val%k) = q * ∑ s ∈ range k, f s := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f (x%k)),
    sum_periodic (fun x => f (x%k)) k (fun x => by rw [Nat.add_mod_right]) q]
  congr 1
  exact sum_congr rfl fun x hx => by rw [Nat.mod_eq_of_lt (mem_range.mp hx)]

private lemma avg_weight (hq : 0 < q) (hk : 0 < k) :
    (𝔼 x : Fin (q*k), 𝔼 y : Fin (q*k),
      (Wt k (x.val%k : ℕ) (y.val%k : ℕ) : ℝ)) ≤ 8 * (Gsum k : ℝ) / k := by
  have e : (∑ x : Fin (q*k), ∑ y : Fin (q*k), Wt k (x.val%k : ℕ) (y.val%k : ℕ)) =
      (q : ℤ)^2 * ∑ s ∈ range k, ∑ t ∈ range k, Wt k s t := by
    have inner (x : Fin (q*k)) := slope_sum q k (fun t => Wt k (x.val%k : ℕ) t)
    beta_reduce at inner
    rw [sum_congr rfl (fun x _ => inner x), ← mul_sum,
      slope_sum q k (fun s => ∑ t ∈ range k, Wt k s t), sq, mul_assoc]
  have h : (∑ s ∈ range k, ∑ t ∈ range k, Wt k s t) ≤ 8 * (k : ℤ) * Gsum k := by
    exact_mod_cast sum_Wt_le k
  have he := e.trans_le (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hh : (∑ x : Fin (q*k), ∑ y : Fin (q*k), (Wt k (x.val%k : ℕ) (y.val%k : ℕ) : ℝ)) ≤
      (q : ℝ)^2 * (8 * k * Gsum k) := by exact_mod_cast he
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_mul, ← sum_div]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  field_simp
  linarith

private lemma folded_energy (hq : 0 < q) (hk : 0 < k) (hd : k ∣ q) :
    energy (folded hq hk hd) ≤ 1 / (2 * (q : ℝ)) + 2 / 3 * (Phi k : ℝ) := by
  let : NeZero (q*k) := ⟨(Nat.mul_pos hq hk).ne'⟩
  have h := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun y _ => point_estimate hq hk hd x y
  simp only [expect_add_distrib, expect_const univ_nonempty, ← expect_div] at h
  unfold energy
  refine (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hw := avg_weight hq hk
  push_cast at hw
  unfold Phi
  push_cast
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hk'] at hw
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hw hq'.le]

/-- A one-block bound retaining the arithmetic dependence on the row count. -/
theorem single_block (k : ℕ) (hk : 1 ≤ k) : coefficient k ≤ 2 / 3 * (Phi k : ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr₀ : 0 < r := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / ε) hr)
  let q := r*k
  have hq : 0 < q := Nat.mul_pos hr₀ hk
  have hd : k ∣ q := dvd_mul_left _ _
  have h := template_bound (Nat.mul_pos hq hk) (folded hq hk hd)
  have hh := folded_energy hq hk hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_mul_of_pos_right r hk
  have he : 1 / (q : ℝ) ≤ ε := by rw [div_le_iff₀ hq']; linarith [(div_lt_iff₀ hε).mp (hr.trans_le hqr)]
  have e : (k : ℝ) / (2 * ((q*k : ℕ) : ℝ)) = 1 / (2 * (q : ℝ)) := by
    push_cast; field_simp
  rw [e] at h
  have aux : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / q := by ring
  linarith

end LatinImbalanceFull
