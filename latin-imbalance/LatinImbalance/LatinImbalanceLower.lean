import LatinImbalance.LatinImbalanceBasic

/-!
# Latin rectangles: the lower bound `I ≥ (n³ − n)/12 − k n (n + 1)/6`

Give weight `+1` to the symbols in the first `⌊n/2⌋` columns of row `0`, weight `−1` to those
in the last `⌊n/2⌋` columns and `0` to the middle one. The weights sum to zero. Writing
`|x − y| = ∑_{h<n} (χ_h x + χ_h y − 2 χ_h x χ_h y)` with `χ_h x = [x < h]`, every row gives
`−∑_{u,v} w_u w_v |cᵢ(u) − cᵢ(v)| = 2 ∑_h (∑_u w_u χ_h(cᵢ u))² ≥ 0`, and row `0` gives exactly
`2 ∑_{h<n} min(h, n − h)² ≥ (n³ − n)/6`. Subtracting `t (∑ w)² = 0` and comparing with
`2 I = ∑_{u≠v} |d − t|` proves the bound. The column condition is not used.

This inequality and this argument are due to T. Valiyaparampil (Project Lemma, release
`latin-rectangle-imbalance-v1.0.0`, 1 December 2026, with a Lean proof). The signed-cut identity
was used earlier by H. Ma and W. Zhang, doi:10.5281/zenodo.24637833. The proof below is a
re-proof.
-/

namespace LatinImbalance

open Finset

/-- The cut indicator `[x < h]`. -/
def chi (x h : ℕ) : ℚ := if x < h then 1 else 0

lemma sum_chi (x n : ℕ) (hx : x < n) : ∑ h ∈ range n, chi x h = ((n - 1 - x : ℕ) : ℚ) := by
  unfold chi
  rw [Finset.sum_boole]
  congr 1
  have : (range n).filter (fun h => x < h) = Ioo x n := by
    ext h; simp only [mem_filter, mem_range, mem_Ioo]; omega
  rw [this, Nat.card_Ioo]
  omega

lemma chi_mul (x y h : ℕ) : chi x h * chi y h = chi (max x y) h := by
  unfold chi
  by_cases hx : x < h <;> by_cases hy : y < h <;> simp [hx, hy, max_lt_iff]

lemma cast_pred_sub (x n : ℕ) (hx : x < n) : ((n - 1 - x : ℕ) : ℚ) = n - 1 - x := by
  have e : n - 1 - x + x + 1 = n := by omega
  have h := congrArg (fun z : ℕ => (z : ℚ)) e
  push_cast at h
  linarith

/-- The cut identity. -/
lemma abs_sub_eq_sum_cuts (x y n : ℕ) (hx : x < n) (hy : y < n) :
    |(x : ℚ) - y| = ∑ h ∈ range n, (chi x h + chi y h - 2 * (chi x h * chi y h)) := by
  simp_rw [chi_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_chi x n hx,
    sum_chi y n hy, sum_chi (max x y) n (max_lt hx hy), cast_pred_sub x n hx, cast_pred_sub y n hy,
    cast_pred_sub _ n (max_lt hx hy)]
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    ring

/-- The weight of column `p`. -/
def wt (n p : ℕ) : ℚ := if 2 * p + 1 < n then 1 else if n < 2 * p + 1 then -1 else 0

lemma wt_reflect (n p : ℕ) (hp : p < n) : wt n (n - 1 - p) = - wt n p := by
  unfold wt
  by_cases h1 : 2 * p + 1 < n
  · have : ¬ 2 * (n - 1 - p) + 1 < n := by omega
    have h2 : n < 2 * (n - 1 - p) + 1 := by omega
    simp [h1, this, h2]
  · by_cases h3 : n < 2 * p + 1
    · have h2 : 2 * (n - 1 - p) + 1 < n := by omega
      simp [h1, h3, h2]
    · have h4 : ¬ 2 * (n - 1 - p) + 1 < n := by omega
      have h5 : ¬ n < 2 * (n - 1 - p) + 1 := by omega
      simp [h1, h3, h4, h5]

lemma sum_wt (n : ℕ) : ∑ p ∈ range n, wt n p = 0 := by
  have h := Finset.sum_range_reflect (fun p => wt n p) n
  have h2 : ∑ j ∈ range n, wt n (n - 1 - j) = - ∑ j ∈ range n, wt n j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => wt_reflect n j (mem_range.mp hj)
  linarith

lemma sq_wt_le (n p : ℕ) : wt n p ^ 2 ≤ 1 := by
  unfold wt; split_ifs <;> norm_num

lemma abs_wt_le (n p : ℕ) : |wt n p| ≤ 1 := by
  unfold wt; split_ifs <;> norm_num

lemma sum_range_wt (n h : ℕ) (hh : h ≤ n) :
    ∑ p ∈ range h, wt n p = ((min h (n - h) : ℕ) : ℚ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold wt
    split_ifs with h1 h2
    · rw [show min (h + 1) (n - (h + 1)) = min h (n - h) + 1 by omega]; push_cast; ring
    · rw [show min h (n - h) = min (h + 1) (n - (h + 1)) + 1 by omega]; push_cast; ring
    · rw [show min (h + 1) (n - (h + 1)) = min h (n - h) by omega]; ring

/-- Partial sums of the weights: the signed cut of row `0` at `h`. -/
lemma sum_wt_lt (n h : ℕ) (hh : h ≤ n) :
    ∑ p ∈ range n, wt n p * chi p h = ((min h (n - h) : ℕ) : ℚ) := by
  have : ∑ p ∈ range n, wt n p * chi p h = ∑ p ∈ range h, wt n p := by
    unfold chi
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext p; simp only [mem_filter, mem_range]; omega
  rw [this, sum_range_wt n h hh]

/-- `12 ∑_{h<n} min(h, n − h)² ≥ n³ − n`, with `4 ∑ min(h, n − h) ≥ n² − 1` carried along. -/
lemma sum_min_sq (n : ℕ) :
    ((n : ℚ) ^ 3 - n) ≤ 12 * ∑ h ∈ range n, (((min h (n - h) : ℕ) : ℚ)) ^ 2 ∧
    ((n : ℚ) ^ 2 - 1) ≤ 4 * ∑ h ∈ range n, (((min h (n - h) : ℕ) : ℚ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | m + 2, ih =>
      obtain ⟨h1, h2⟩ := ih m (by omega)
      have shift : ∀ f : ℕ → ℚ,
          ∑ h ∈ range (m + 2), f (min h (m + 2 - h)) =
            f 0 + ∑ h ∈ range m, f (min h (m - h) + 1) + f 1 := by
        intro f
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have e : ∀ h ∈ range m, min (h + 1) (m + 2 - (h + 1)) = min h (m - h) + 1 := by
          intro h hh; have := mem_range.mp hh; omega
        rw [Finset.sum_congr rfl fun h hh => congrArg f (e h hh)]
        simp only [show min (m + 1) (m + 2 - (m + 1)) = 1 by omega, show min 0 (m + 2 - 0) = 0 by omega]
        ring
      rw [shift (fun x => ((x : ℕ) : ℚ) ^ 2), shift (fun x => ((x : ℕ) : ℚ))]
      have e2 : ∀ h, (((min h (m - h) + 1 : ℕ) : ℚ)) ^ 2 =
          ((min h (m - h) : ℕ) : ℚ) ^ 2 + 2 * ((min h (m - h) : ℕ) : ℚ) + 1 := by
        intro h; rw [Nat.cast_add, Nat.cast_one]; ring
      have e1 : ∀ h, (((min h (m - h) + 1 : ℕ) : ℚ)) = ((min h (m - h) : ℕ) : ℚ) + 1 := by
        intro h; rw [Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl (fun h _ => e2 h), Finset.sum_congr rfl (fun h _ => e1 h),
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_add, Nat.cast_ofNat]
      constructor <;> nlinarith

section main

variable {k n : ℕ}

theorem lower_bound (hk : 1 ≤ k) (L : LatinRect k n) :
    ((n : ℚ) ^ 3 - n) / 12 - (k : ℚ) * n * (n + 1) / 6 ≤ L.imbalance := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  let c : Fin k → Fin n → ℕ := fun i u => (L.col i u : ℕ)
  have hc : ∀ i u, c i u < n := fun i u => (L.col i u).isLt
  let w : Fin n → ℚ := fun u => wt n (c i0 u)
  -- reindex sums over symbols by the columns of row 0
  have reindex : ∀ f : ℕ → ℚ, ∑ u : Fin n, f (c i0 u) = ∑ p ∈ range n, f p := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp (L.col i0 : Fin n ≃ Fin n) (fun p : Fin n => f p)
  have hw0 : ∑ u, w u = 0 := by rw [reindex (wt n)]; exact sum_wt n
  have hw2 : ∑ u, w u ^ 2 ≤ n := by
    calc ∑ u, w u ^ 2 ≤ ∑ _u : Fin n, (1 : ℚ) := Finset.sum_le_sum fun u _ => sq_wt_le _ _
      _ = n := by simp
  -- the signed cut sums of row i at h
  let s : Fin k → ℕ → ℚ := fun i h => ∑ u, w u * chi (c i u) h
  have row_identity : ∀ i : Fin k,
      ∑ u, ∑ v, w u * w v * |((c i u : ℕ) : ℚ) - c i v| = -2 * ∑ h ∈ range n, s i h ^ 2 := by
    intro i
    have : ∀ u v, w u * w v * |((c i u : ℕ) : ℚ) - c i v| =
        ∑ h ∈ range n, ((w u * chi (c i u) h) * w v + w u * (w v * chi (c i v) h)
          - 2 * ((w u * chi (c i u) h) * (w v * chi (c i v) h))) := by
      intro u v
      rw [abs_sub_eq_sum_cuts _ _ n (hc i u) (hc i v), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    simp_rw [this]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hw0]
    simp only [s, sq]
    ring
  have row0 : s i0 = fun h => ∑ p ∈ range n, wt n p * chi p h := by
    funext h
    exact reindex (fun p => wt n p * chi p h)
  -- the weighted distance sum
  have hA : ∑ u, ∑ v, w u * w v * L.dist u v ≤ -2 * ∑ h ∈ range n, (((min h (n - h) : ℕ) : ℚ)) ^ 2 := by
    have : ∑ u, ∑ v, w u * w v * L.dist u v =
        ∑ i : Fin k, ∑ u, ∑ v, w u * w v * |((c i u : ℕ) : ℚ) - c i v| := by
      unfold LatinRect.dist
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm), Finset.sum_comm]
    rw [this, Finset.sum_congr rfl (fun i _ => row_identity i)]
    have hle : -2 * ∑ h ∈ range n, s i0 h ^ 2 ≥ ∑ i : Fin k, -2 * ∑ h ∈ range n, s i h ^ 2 := by
      have := Finset.single_le_sum (f := fun i : Fin k => 2 * ∑ h ∈ range n, s i h ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i0)
      rw [show ∑ i : Fin k, -2 * ∑ h ∈ range n, s i h ^ 2 =
        -(∑ i : Fin k, 2 * ∑ h ∈ range n, s i h ^ 2) by rw [← Finset.sum_neg_distrib]; ring_nf]
      linarith
    have hs0 : ∑ h ∈ range n, s i0 h ^ 2 = ∑ h ∈ range n, (((min h (n - h) : ℕ) : ℚ)) ^ 2 := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [row0]; simp only
      rw [sum_wt_lt n h (le_of_lt (mem_range.mp hh))]
    linarith
  -- split off the diagonal
  set t := target k n
  have hsplit : ∑ u, ∑ v, w u * w v * (L.dist u v - t) =
      ∑ u, ∑ v, (if u ≠ v then w u * w v * (L.dist u v - t) else 0) - t * ∑ u, w u ^ 2 := by
    have : ∀ u, ∑ v, w u * w v * (L.dist u v - t) =
        ∑ v, (if u ≠ v then w u * w v * (L.dist u v - t) else 0) - t * w u ^ 2 := by
      intro u
      have e : ∀ v, w u * w v * (L.dist u v - t) =
          (if u ≠ v then w u * w v * (L.dist u v - t) else 0) +
            (if u = v then w u * w v * (L.dist u v - t) else 0) := by
        intro v
        by_cases h : u = v
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, L.dist_self]
      ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.mul_sum]
  have htot : ∑ u, ∑ v, w u * w v * (L.dist u v - t) = ∑ u, ∑ v, w u * w v * L.dist u v := by
    have : ∀ u, ∑ v, w u * w v * (L.dist u v - t) = ∑ v, w u * w v * L.dist u v - t * w u * ∑ v, w v := by
      intro u
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [this, hw0, mul_zero, sub_zero]
  have habs : -∑ u, ∑ v, (if u ≠ v then w u * w v * (L.dist u v - t) else 0) ≤ 2 * L.imbalance := by
    rw [L.two_mul_imbalance, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : u ≠ v
    · simp only [h, ite_true, ne_eq, not_false_eq_true]
      have h1 : |w u * w v| ≤ 1 := by
        rw [abs_mul]
        calc |w u| * |w v| ≤ 1 * 1 :=
              mul_le_mul (abs_wt_le _ _) (abs_wt_le _ _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc -(w u * w v * (L.dist u v - t)) ≤ |w u * w v * (L.dist u v - t)| := neg_le_abs _
        _ = |w u * w v| * |L.dist u v - t| := abs_mul _ _
        _ ≤ 1 * |L.dist u v - t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |L.dist u v - t| := one_mul _
    · simp [h]
  obtain ⟨hF, -⟩ := sum_min_sq n
  have ht : 0 ≤ t := by unfold t target; positivity
  have : t * ∑ u, w u ^ 2 ≤ t * n := mul_le_mul_of_nonneg_left hw2 ht
  have tdef : t = (k : ℚ) * ((n : ℚ) + 1) / 3 := rfl
  rw [tdef] at this
  nlinarith

end main

theorem lowerBoundStatement : LowerBoundStatement := fun _ _ hk _ L => lower_bound hk L

end LatinImbalance
