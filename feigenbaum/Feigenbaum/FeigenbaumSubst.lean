import Feigenbaum.FeigenbaumAlgebra

/-!
# Substitution of one absolutely summable series into another

For `a v : X` with `‖v‖ ≤ 1`, `sub a v = ∑ a k • v ^ k` is the coefficient sequence of the
composite series `a ∘ v`. This file proves the bounds used in the fixed-point argument:

* `norm_sub_le`: `‖sub a v‖ ≤ ‖a‖`;
* `norm_sub_sub_le`: Lipschitz dependence on `v` in a ball of radius `ρ < 1`;
* `norm_sub_second`: the first-order expansion in `v` with the derivative series `dsub a v`
  and an explicit quadratic remainder.
-/

namespace Feigenbaum

open Finset

/-- Substitution `a ∘ v` in coefficient form. -/
noncomputable def sub (a v : X) : X := ∑' k, a k • v ^ k

theorem norm_pow_le_pow {ρ : ℝ} {v : X} (hv : ‖v‖ ≤ ρ) (k : ℕ) : ‖v ^ k‖ ≤ ρ ^ k :=
  (norm_pow_le v k).trans (pow_le_pow_left₀ (norm_nonneg v) hv k)

theorem norm_pow_le_one {v : X} (hv : ‖v‖ ≤ 1) (k : ℕ) : ‖v ^ k‖ ≤ 1 := by
  simpa using norm_pow_le_pow hv k

theorem norm_term_le {v : X} (hv : ‖v‖ ≤ 1) (a : X) (k : ℕ) : ‖a k • v ^ k‖ ≤ |a k| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_pow_le_one hv k)

theorem sub_summable {v : X} (hv : ‖v‖ ≤ 1) (a : X) : Summable fun k => a k • v ^ k :=
  Summable.of_norm_bounded (summable_abs a) (norm_term_le hv a)

theorem sub_hasSum {v : X} (hv : ‖v‖ ≤ 1) (a : X) : HasSum (fun k => a k • v ^ k) (sub a v) :=
  (sub_summable hv a).hasSum

theorem norm_sub_le {v : X} (hv : ‖v‖ ≤ 1) (a : X) : ‖sub a v‖ ≤ ‖a‖ := by
  rw [norm_eq a]
  exact tsum_of_norm_bounded (summable_abs a).hasSum (norm_term_le hv a)

theorem sub_add {v : X} (hv : ‖v‖ ≤ 1) (a b : X) : sub (a + b) v = sub a v + sub b v := by
  refine HasSum.unique (sub_hasSum hv (a + b)) ?_
  have h := (sub_hasSum hv a).add (sub_hasSum hv b)
  refine h.congr_fun fun k => ?_
  simp [add_smul]

theorem sub_smul {v : X} (hv : ‖v‖ ≤ 1) (r : ℝ) (a : X) : sub (r • a) v = r • sub a v := by
  refine HasSum.unique (sub_hasSum hv (r • a)) ?_
  have h := (sub_hasSum hv a).const_smul r
  refine h.congr_fun fun k => ?_
  simp [smul_smul]

/-- Substitution into a fixed `v` as a bounded linear map of the outer series. -/
noncomputable def subL (v : X) (hv : ‖v‖ ≤ 1) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun a => sub a v
      map_add' := sub_add hv
      map_smul' := fun r a => by simp [sub_smul hv] }
    1 (fun a => by rw [one_mul]; exact norm_sub_le hv a)

theorem subL_apply (v : X) (hv : ‖v‖ ≤ 1) (a : X) : subL v hv a = sub a v := rfl

theorem sub_sub' {v : X} (hv : ‖v‖ ≤ 1) (a b : X) : sub (a - b) v = sub a v - sub b v := by
  have := (subL v hv).map_sub a b
  simpa [subL_apply] using this

theorem sub_e (k : ℕ) (v : X) : sub (e k) v = v ^ k := by
  unfold sub
  rw [tsum_eq_single k]
  · simp [e_apply]
  · intro n hn
    simp [e_apply, hn]

theorem sub_one (v : X) : sub 1 v = 1 := by
  have h := sub_e 0 v
  rwa [pow_zero, e_zero] at h

theorem sub_w_mul {v : X} (hv : ‖v‖ ≤ 1) (a : X) : sub (w * a) v = v * sub a v := by
  have h1 : HasSum (fun k => (w * a) (k + 1) • v ^ (k + 1)) (sub (w * a) v) := by
    have h := (hasSum_nat_add_iff' 1).mpr (sub_hasSum hv (w * a))
    simpa [w_mul_apply_zero] using h
  have h2 : HasSum (fun k => v * (a k • v ^ k)) (v * sub a v) := (sub_hasSum hv a).mul_left v
  refine HasSum.unique h1 (h2.congr_fun fun k => ?_)
  rw [w_mul_apply_succ, pow_succ, mul_smul_comm, mul_comm]

/-! ### Dependence on the inner series -/

theorem geom_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (k : ℕ) :
    ∑ j ∈ range k, ρ ^ j ≤ 1 / (1 - ρ) := by
  have h := mul_neg_geom_sum ρ k
  have hpos : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ hpos]
  have hk : 0 ≤ ρ ^ k := pow_nonneg h0 k
  nlinarith

theorem succ_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ρ ^ k ≤ ∑ j ∈ range (k + 1), ρ ^ j := by
  have h : ∑ _j ∈ range (k + 1), ρ ^ k ≤ ∑ j ∈ range (k + 1), ρ ^ j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact pow_le_pow_of_le_one h0 h1 hj'
  simpa using h

theorem norm_pow_sub_pow_le {ρ : ℝ} {a b : X} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (h1 : ρ ≤ 1)
    (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ (∑ j ∈ range k, ρ ^ j) * ‖a - b‖ := by
  have h0 : 0 ≤ ρ := (norm_nonneg a).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e1, Finset.sum_range_succ]
    have hbk : ‖b ^ k‖ ≤ ρ ^ k := norm_pow_le_pow hb k
    have hS : 0 ≤ ∑ j ∈ range k, ρ ^ j := Finset.sum_nonneg fun j _ => pow_nonneg h0 j
    calc ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖
        ≤ ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ * ‖b ^ k‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ((∑ j ∈ range k, ρ ^ j) * ‖a - b‖) + ‖a - b‖ * ρ ^ k :=
          add_le_add (mul_le_mul (ha.trans h1) ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hbk (norm_nonneg _))
      _ = (∑ j ∈ range k, ρ ^ j + ρ ^ k) * ‖a - b‖ := by ring

theorem norm_pow_sub_pow_le' {ρ : ℝ} {a b : X} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (h1 : ρ < 1)
    (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ 1 / (1 - ρ) * ‖a - b‖ :=
  (norm_pow_sub_pow_le ha hb h1.le k).trans
    (mul_le_mul_of_nonneg_right (geom_le ((norm_nonneg a).trans ha) h1 k) (norm_nonneg _))

theorem tsum_abs_succ_le (a : X) : ∑' k, |a (k + 1)| ≤ ‖a‖ := by
  rw [norm_eq a, (summable_abs a).tsum_eq_zero_add]
  linarith [abs_nonneg (a 0)]

theorem summable_abs_succ (a : X) : Summable fun k => |a (k + 1)| :=
  (summable_nat_add_iff 1).mpr (summable_abs a)

/-- Lipschitz dependence of the substitution on the inner series. -/
theorem norm_sub_sub_le {ρ : ℝ} {v1 v2 : X} (h1 : ρ < 1) (hv1 : ‖v1‖ ≤ ρ) (hv2 : ‖v2‖ ≤ ρ)
    (a : X) : ‖sub a v1 - sub a v2‖ ≤ ‖a‖ * (1 / (1 - ρ) * ‖v1 - v2‖) := by
  have hs : HasSum (fun k => a k • v1 ^ k - a k • v2 ^ k) (sub a v1 - sub a v2) :=
    (sub_hasSum (hv1.trans h1.le) a).sub (sub_hasSum (hv2.trans h1.le) a)
  have hg : HasSum (fun k => |a k| * (1 / (1 - ρ) * ‖v1 - v2‖))
      (‖a‖ * (1 / (1 - ρ) * ‖v1 - v2‖)) := by
    rw [norm_eq a]
    exact (summable_abs a).hasSum.mul_right _
  refine hs.norm_le_of_bounded hg fun k => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le' hv1 hv2 h1 k) (abs_nonneg _)

/-- Second-order control of powers around a base point `c`. -/
theorem norm_pow_second {ρ η : ℝ} {a b c : X} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (h1 : ρ < 1) (hac : ‖a - c‖ ≤ η) (hbc : ‖b - c‖ ≤ η) (k : ℕ) :
    ‖a ^ (k + 1) - b ^ (k + 1) - ((k + 1 : ℕ) : X) * c ^ k * (a - b)‖
      ≤ 2 * (1 / (1 - ρ)) ^ 2 * η * ‖a - b‖ := by
  have h0 : 0 ≤ ρ := (norm_nonneg a).trans ha
  have hη : 0 ≤ η := (norm_nonneg _).trans hac
  have hpos : 0 < 1 - ρ := by linarith
  obtain ⟨cc, hcc_def⟩ : ∃ cc : ℝ, 1 / (1 - ρ) = cc := ⟨_, rfl⟩
  rw [hcc_def]
  have hcc : cc * (1 - ρ) = 1 := by rw [← hcc_def]; field_simp
  have hcc0 : 0 ≤ cc := by rw [← hcc_def]; positivity
  induction k with
  | zero =>
    have : a ^ (0 + 1) - b ^ (0 + 1) - ((0 + 1 : ℕ) : X) * c ^ 0 * (a - b) = 0 := by
      push_cast; ring
    rw [this, norm_zero]
    positivity
  | succ k ih =>
    have e1 : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) - ((k + 1 + 1 : ℕ) : X) * c ^ (k + 1) * (a - b)
        = a * (a ^ (k + 1) - b ^ (k + 1) - ((k + 1 : ℕ) : X) * c ^ k * (a - b))
          + (((k + 1 : ℕ) : X) * c ^ k * (a - c) + (b ^ (k + 1) - c ^ (k + 1))) * (a - b) := by
      push_cast; ring
    rw [e1]
    have hck : ‖c ^ k‖ ≤ ρ ^ k := norm_pow_le_pow hc k
    have hnat : ‖((k + 1 : ℕ) : X)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
      have := Nat.norm_cast_le (α := X) (k + 1)
      simpa using this
    have hA : ‖((k + 1 : ℕ) : X) * c ^ k * (a - c)‖ ≤ cc * η := by
      calc ‖((k + 1 : ℕ) : X) * c ^ k * (a - c)‖
          ≤ ‖((k + 1 : ℕ) : X)‖ * ‖c ^ k‖ * ‖a - c‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k * η :=
            mul_le_mul (mul_le_mul hnat hck (norm_nonneg _) (Nat.cast_nonneg _)) hac
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 k))
        _ ≤ cc * η :=
            mul_le_mul_of_nonneg_right
              ((succ_mul_pow_le h0 h1.le k).trans ((geom_le h0 h1 (k + 1)).trans_eq hcc_def)) hη
    have hB : ‖b ^ (k + 1) - c ^ (k + 1)‖ ≤ cc * η := by
      have h := norm_pow_sub_pow_le' hb hc h1 (k + 1)
      rw [hcc_def] at h
      exact h.trans (mul_le_mul_of_nonneg_left hbc hcc0)
    have hD : 0 ≤ ‖a - b‖ := norm_nonneg _
    calc ‖a * (a ^ (k + 1) - b ^ (k + 1) - ((k + 1 : ℕ) : X) * c ^ k * (a - b))
          + (((k + 1 : ℕ) : X) * c ^ k * (a - c) + (b ^ (k + 1) - c ^ (k + 1))) * (a - b)‖
        ≤ ‖a‖ * ‖a ^ (k + 1) - b ^ (k + 1) - ((k + 1 : ℕ) : X) * c ^ k * (a - b)‖
          + ‖((k + 1 : ℕ) : X) * c ^ k * (a - c) + (b ^ (k + 1) - c ^ (k + 1))‖ * ‖a - b‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ρ * (2 * cc ^ 2 * η * ‖a - b‖) + (cc * η + cc * η) * ‖a - b‖ :=
          add_le_add (mul_le_mul ha ih (norm_nonneg _) h0)
            (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hA hB)) hD)
      _ = 2 * cc ^ 2 * η * ‖a - b‖ := by
          linear_combination (-(2 * cc * η * ‖a - b‖)) * hcc

/-- The derivative series of `a` evaluated at `v`: `∑ (k+1) a (k+1) v ^ k`. -/
noncomputable def dsub (a v : X) : X := ∑' k, a (k + 1) • (((k + 1 : ℕ) : X) * v ^ k)

theorem norm_dterm_le {ρ : ℝ} {v : X} (h1 : ρ < 1) (hv : ‖v‖ ≤ ρ) (a : X) (k : ℕ) :
    ‖a (k + 1) • (((k + 1 : ℕ) : X) * v ^ k)‖ ≤ |a (k + 1)| * (1 / (1 - ρ)) := by
  have h0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnat : ‖((k + 1 : ℕ) : X)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
    have := Nat.norm_cast_le (α := X) (k + 1)
    simpa using this
  calc ‖((k + 1 : ℕ) : X) * v ^ k‖ ≤ ‖((k + 1 : ℕ) : X)‖ * ‖v ^ k‖ := norm_mul_le _ _
    _ ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k :=
        mul_le_mul hnat (norm_pow_le_pow hv k) (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ 1 / (1 - ρ) := (succ_mul_pow_le h0 h1.le k).trans (geom_le h0 h1 (k + 1))

theorem dsub_hasSum {ρ : ℝ} {v : X} (h1 : ρ < 1) (hv : ‖v‖ ≤ ρ) (a : X) :
    HasSum (fun k => a (k + 1) • (((k + 1 : ℕ) : X) * v ^ k)) (dsub a v) :=
  (Summable.of_norm_bounded ((summable_abs_succ a).mul_right _) (norm_dterm_le h1 hv a)).hasSum

theorem norm_dsub_le {ρ : ℝ} {v : X} (h1 : ρ < 1) (hv : ‖v‖ ≤ ρ) (a : X) :
    ‖dsub a v‖ ≤ ‖a‖ * (1 / (1 - ρ)) := by
  have h0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  have hpos : 0 < 1 - ρ := by linarith
  have hg : HasSum (fun k => |a (k + 1)| * (1 / (1 - ρ))) ((∑' k, |a (k + 1)|) * (1 / (1 - ρ))) :=
    (summable_abs_succ a).hasSum.mul_right _
  refine ((dsub_hasSum h1 hv a).norm_le_of_bounded hg (norm_dterm_le h1 hv a)).trans ?_
  exact mul_le_mul_of_nonneg_right (tsum_abs_succ_le a) (by positivity)

/-- First-order expansion of the substitution in the inner series, with quadratic remainder. -/
theorem norm_sub_second {ρ η : ℝ} {v1 v2 vb : X} (h1 : ρ < 1) (hv1 : ‖v1‖ ≤ ρ)
    (hv2 : ‖v2‖ ≤ ρ) (hvb : ‖vb‖ ≤ ρ) (h1b : ‖v1 - vb‖ ≤ η) (h2b : ‖v2 - vb‖ ≤ η) (a : X) :
    ‖sub a v1 - sub a v2 - dsub a vb * (v1 - v2)‖
      ≤ ‖a‖ * (2 * (1 / (1 - ρ)) ^ 2 * η * ‖v1 - v2‖) := by
  have s1 : HasSum (fun k => a (k + 1) • v1 ^ (k + 1)) (sub a v1 - a 0 • 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (sub_hasSum (hv1.trans h1.le) a)
    simpa using h
  have s2 : HasSum (fun k => a (k + 1) • v2 ^ (k + 1)) (sub a v2 - a 0 • 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (sub_hasSum (hv2.trans h1.le) a)
    simpa using h
  have s3 : HasSum (fun k => a (k + 1) • (((k + 1 : ℕ) : X) * vb ^ k) * (v1 - v2))
      (dsub a vb * (v1 - v2)) := (dsub_hasSum h1 hvb a).mul_right _
  have hs := (s1.sub s2).sub s3
  have hval : sub a v1 - a 0 • (1 : X) - (sub a v2 - a 0 • 1) - dsub a vb * (v1 - v2)
      = sub a v1 - sub a v2 - dsub a vb * (v1 - v2) := by abel
  rw [hval] at hs
  have hB : 0 ≤ 2 * (1 / (1 - ρ)) ^ 2 * η * ‖v1 - v2‖ := by
    have hη : 0 ≤ η := (norm_nonneg _).trans h1b
    positivity
  have hg : HasSum (fun k => |a (k + 1)| * (2 * (1 / (1 - ρ)) ^ 2 * η * ‖v1 - v2‖))
      ((∑' k, |a (k + 1)|) * (2 * (1 / (1 - ρ)) ^ 2 * η * ‖v1 - v2‖)) :=
    (summable_abs_succ a).hasSum.mul_right _
  refine (hs.norm_le_of_bounded hg fun k => ?_).trans
    (mul_le_mul_of_nonneg_right (tsum_abs_succ_le a) hB)
  have e1 : a (k + 1) • v1 ^ (k + 1) - a (k + 1) • v2 ^ (k + 1)
      - a (k + 1) • (((k + 1 : ℕ) : X) * vb ^ k) * (v1 - v2)
      = a (k + 1) • (v1 ^ (k + 1) - v2 ^ (k + 1) - ((k + 1 : ℕ) : X) * vb ^ k * (v1 - v2)) := by
    rw [smul_sub, smul_sub, smul_mul_assoc]
  rw [e1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_pow_second hv1 hv2 hvb h1 h1b h2b k) (abs_nonneg _)

end Feigenbaum
