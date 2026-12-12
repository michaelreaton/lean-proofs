import Mathlib

/-!
# The Banach algebra of absolutely summable Taylor coefficients

`X = ℓ¹(ℕ, ℝ)` with the Cauchy product. An element `a` stands for the power series
`∑ a n * t ^ n`, which converges absolutely for `|t| ≤ 1`. The norm is `‖a‖ = ∑ |a n|`; it is
submultiplicative, `‖1‖ = 1`, and the operator norm of a bounded linear map is controlled by
its values on the basis vectors `e k` (the "column" bound `opNorm_le_of_basis`).

This is the function space used for the computer-assisted proof of Lanford's theorem on the
Feigenbaum fixed point (`FeigenbaumMain.lean`).
-/

namespace Feigenbaum

open scoped ENNReal BigOperators
open Finset

/-- Absolutely summable real sequences. -/
abbrev X : Type := lp (fun _ : ℕ => ℝ) 1

theorem summable_abs (a : X) : Summable fun n => |a n| := by
  have h := (lp.memℓp a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa using h

theorem norm_eq (a : X) : ‖a‖ = ∑' n, |a n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

theorem abs_apply_le (a : X) (n : ℕ) : |a n| ≤ ‖a‖ := by
  have := lp.norm_apply_le_norm (p := 1) (by norm_num) a n
  simpa using this

/-- Cauchy product of coefficient sequences. -/
def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2

theorem conv_memℓp (a b : X) : Memℓp (conv (fun n => a n) (fun n => b n)) 1 := by
  apply memℓp_gen
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => a n) (g := fun n => b n)
    (by simpa using summable_abs a) (by simpa using summable_abs b)
  simpa [conv] using h

instance instMulX : Mul X := ⟨fun a b => ⟨conv (fun n => a n) (fun n => b n), conv_memℓp a b⟩⟩

/-- A single entry `r` at index `k`. -/
noncomputable def sg (k : ℕ) (r : ℝ) : X := lp.single (E := fun _ : ℕ => ℝ) 1 k r

theorem sg_apply (k : ℕ) (r : ℝ) (n : ℕ) : sg k r n = if n = k then r else 0 := by
  unfold sg
  rw [lp.single_apply]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

theorem norm_sg (k : ℕ) (r : ℝ) : ‖sg k r‖ = |r| := by
  unfold sg
  rw [lp.norm_single (by norm_num)]
  simp

noncomputable instance instOneX : One X := ⟨sg 0 1⟩

theorem mul_apply (a b : X) (n : ℕ) :
    (a * b) n = ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2 := rfl

theorem one_apply (n : ℕ) : (1 : X) n = if n = 0 then 1 else 0 := by
  change sg 0 1 n = _
  rw [sg_apply]

/-- The formal power series of a coefficient sequence. -/
noncomputable def toPS (a : X) : PowerSeries ℝ := PowerSeries.mk fun n => a n

theorem toPS_injective : Function.Injective toPS := by
  intro a b h
  apply lp.ext
  funext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [toPS] using this

theorem toPS_mul (a b : X) : toPS (a * b) = toPS a * toPS b := by
  ext n
  simp [toPS, PowerSeries.coeff_mul, mul_apply]

theorem toPS_add (a b : X) : toPS (a + b) = toPS a + toPS b := by
  ext n
  simp [toPS]

theorem toPS_zero : toPS 0 = 0 := by
  ext n
  simp [toPS]

theorem toPS_one : toPS 1 = 1 := by
  ext n
  simp [toPS, one_apply, PowerSeries.coeff_one]

theorem toPS_smul (r : ℝ) (a : X) : toPS (r • a) = r • toPS a := by
  ext n
  simp [toPS]

noncomputable instance instCommRingX : CommRing X :=
  { (inferInstance : AddCommGroup X) with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b c => toPS_injective (by simp [toPS_mul, toPS_add, mul_add])
    right_distrib := fun a b c => toPS_injective (by simp [toPS_mul, toPS_add, add_mul])
    zero_mul := fun a => toPS_injective (by simp [toPS_mul, toPS_zero])
    mul_zero := fun a => toPS_injective (by simp [toPS_mul, toPS_zero])
    mul_assoc := fun a b c => toPS_injective (by simp [toPS_mul, mul_assoc])
    one_mul := fun a => toPS_injective (by simp [toPS_mul, toPS_one])
    mul_one := fun a => toPS_injective (by simp [toPS_mul, toPS_one])
    mul_comm := fun a b => toPS_injective (by simp [toPS_mul, mul_comm]) }

theorem toPS_pow (a : X) (k : ℕ) : toPS (a ^ k) = toPS a ^ k := by
  induction k with
  | zero => simp [toPS_one]
  | succ k ih => rw [pow_succ, toPS_mul, ih, pow_succ]

theorem norm_mul_le_X (a b : X) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq, norm_eq, norm_eq]
  have ha := summable_abs a
  have hb := summable_abs b
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => |a n|) (g := fun n => |b n|)
    (by simpa using ha) (by simpa using hb)
  rw [hprod]
  have hs : Summable fun n => ∑ kl ∈ antidiagonal n, |a kl.1| * |b kl.2| := by
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => |a n|) (g := fun n => |b n|)
      (by simpa using ha) (by simpa using hb)
    refine h.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun kl _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine (summable_abs (a * b)).tsum_le_tsum (fun n => ?_) hs
  rw [mul_apply]
  calc |∑ kl ∈ antidiagonal n, a kl.1 * b kl.2|
      ≤ ∑ kl ∈ antidiagonal n, |a kl.1 * b kl.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ kl ∈ antidiagonal n, |a kl.1| * |b kl.2| := by simp [abs_mul]

noncomputable instance instNormedCommRingX : NormedCommRing X :=
  { (inferInstance : NormedAddCommGroup X), instCommRingX with
    norm_mul_le := norm_mul_le_X }

noncomputable instance instAlgebraX : Algebra ℝ X :=
  Algebra.ofModule
    (fun r a b => toPS_injective (by simp [toPS_mul, toPS_smul]))
    (fun r a b => toPS_injective (by simp [toPS_mul, toPS_smul]))

noncomputable instance instNormedAlgebraX : NormedAlgebra ℝ X := ⟨fun r a => norm_smul_le r a⟩

instance instNormOneClassX : NormOneClass X :=
  ⟨by
    change ‖sg 0 1‖ = 1
    rw [norm_sg]
    simp⟩

/-- The basis vector with a single `1` at index `k`. -/
noncomputable def e (k : ℕ) : X := sg k 1

/-- The generator: the coefficient sequence of the series `t`. -/
noncomputable def w : X := e 1

theorem e_apply (k n : ℕ) : e k n = if n = k then 1 else 0 := sg_apply k 1 n

theorem norm_e (k : ℕ) : ‖e k‖ = 1 := by
  unfold e
  rw [norm_sg]
  simp

theorem norm_w : ‖w‖ = 1 := norm_e 1

theorem e_zero : e 0 = 1 := rfl

theorem toPS_w : toPS w = PowerSeries.X := by
  ext n
  simp [toPS, w, e_apply, PowerSeries.coeff_X]

theorem toPS_e (k : ℕ) : toPS (e k) = PowerSeries.X ^ k := by
  ext n
  simp [toPS, e_apply, PowerSeries.coeff_X_pow]

theorem e_eq_pow (k : ℕ) : e k = w ^ k :=
  toPS_injective (by rw [toPS_e, toPS_pow, toPS_w])

theorem w_mul_apply_zero (a : X) : (w * a) 0 = 0 := by
  have h : (w * a) 0 = PowerSeries.coeff 0 (toPS (w * a)) := by simp [toPS]
  rw [h, toPS_mul, toPS_w, PowerSeries.coeff_zero_X_mul]

theorem w_mul_apply_succ (a : X) (n : ℕ) : (w * a) (n + 1) = a n := by
  have h : (w * a) (n + 1) = PowerSeries.coeff (n + 1) (toPS (w * a)) := by simp [toPS]
  rw [h, toPS_mul, toPS_w, PowerSeries.coeff_succ_X_mul]
  simp [toPS]

theorem smul_apply (r : ℝ) (a : X) (n : ℕ) : (r • a) n = r * a n := by
  simp

theorem single_eq_smul_e (k : ℕ) (r : ℝ) :
    lp.single (E := fun _ : ℕ => ℝ) 1 k r = r • e k := by
  apply lp.ext
  funext n
  change sg k r n = (r • e k) n
  rw [smul_apply, e_apply, sg_apply]
  by_cases h : n = k
  · simp [h]
  · simp [h]

/-- Every element is the sum of its coordinates times the basis vectors. -/
theorem hasSum_basis (a : X) : HasSum (fun k => a k • e k) a := by
  have h := lp.hasSum_single (p := 1) (E := fun _ : ℕ => ℝ) (by norm_num) a
  simpa [single_eq_smul_e] using h

/-- Column bound: in `ℓ¹` a bounded linear map is bounded by its values on the basis. -/
theorem opNorm_le_of_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : X →L[ℝ] E) (κ : ℝ) (h : ∀ k, ‖M (e k)‖ ≤ κ) (a : X) : ‖M a‖ ≤ κ * ‖a‖ := by
  have h1 : HasSum (fun k => M (a k • e k)) (M a) := (hasSum_basis a).mapL M
  have h2 : HasSum (fun k => κ * |a k|) (κ * ‖a‖) := by
    rw [norm_eq]
    exact (summable_abs a).hasSum.mul_left κ
  refine h1.norm_le_of_bounded h2 fun k => ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)

/-- The zeroth coefficient as a bounded functional. -/
noncomputable def c0 : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => a 0
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
    1 (fun a => by rw [one_mul]; exact abs_apply_le a 0)

theorem c0_apply (a : X) : c0 a = a 0 := rfl

theorem abs_c0_le (a : X) : |c0 a| ≤ ‖a‖ := abs_apply_le a 0

/-! ### Evaluation at a real point of the closed unit interval -/

/-- The value of the power series `a` at `t`. -/
noncomputable def evl (t : ℝ) (a : X) : ℝ := ∑' n, a n * t ^ n

theorem evl_summable_abs {t : ℝ} (ht : |t| ≤ 1) (a : X) : Summable fun n => |a n * t ^ n| := by
  refine (summable_abs a).of_nonneg_of_le (fun n => abs_nonneg _) fun n => ?_
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem evl_summable {t : ℝ} (ht : |t| ≤ 1) (a : X) : Summable fun n => a n * t ^ n :=
  (evl_summable_abs ht a).of_abs

theorem abs_evl_le {t : ℝ} (ht : |t| ≤ 1) (a : X) : |evl t a| ≤ ‖a‖ := by
  rw [norm_eq]
  have h1 : |evl t a| ≤ ∑' n, |a n * t ^ n| := by
    have := norm_tsum_le_tsum_norm (f := fun n => a n * t ^ n)
      (by simpa using evl_summable_abs ht a)
    simpa [evl] using this
  refine h1.trans ((evl_summable_abs ht a).tsum_le_tsum (fun n => ?_) (summable_abs a))
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem evl_add {t : ℝ} (ht : |t| ≤ 1) (a b : X) : evl t (a + b) = evl t a + evl t b := by
  unfold evl
  rw [← (evl_summable ht a).tsum_add (evl_summable ht b)]
  refine tsum_congr fun n => ?_
  simp [add_mul]

theorem evl_smul (t : ℝ) (r : ℝ) (a : X) : evl t (r • a) = r * evl t a := by
  unfold evl
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp [mul_assoc]

theorem evl_one (t : ℝ) : evl t 1 = 1 := by
  unfold evl
  rw [tsum_eq_single 0]
  · simp [one_apply]
  · intro n hn
    simp [one_apply, hn]

theorem evl_w (t : ℝ) : evl t w = t := by
  unfold evl
  rw [tsum_eq_single 1]
  · simp [w, e_apply]
  · intro n hn
    simp [w, e_apply, hn]

theorem evl_mul {t : ℝ} (ht : |t| ≤ 1) (a b : X) : evl t (a * b) = evl t a * evl t b := by
  unfold evl
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => a n * t ^ n) (g := fun n => b n * t ^ n)
    (by simpa using evl_summable_abs ht a) (by simpa using evl_summable_abs ht b)]
  refine tsum_congr fun n => ?_
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hn : kl.1 + kl.2 = n := by simpa using hkl
  rw [← hn, pow_add]
  ring

/-- Evaluation at `t` with `|t| ≤ 1` as a bounded functional. -/
noncomputable def evlL (t : ℝ) (ht : |t| ≤ 1) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := evl t
      map_add' := evl_add ht
      map_smul' := fun r a => by simp [evl_smul] }
    1 (fun a => by rw [one_mul]; exact abs_evl_le ht a)

theorem evlL_apply (t : ℝ) (ht : |t| ≤ 1) (a : X) : evlL t ht a = evl t a := rfl

theorem evl_pow {t : ℝ} (ht : |t| ≤ 1) (a : X) (k : ℕ) : evl t (a ^ k) = evl t a ^ k := by
  induction k with
  | zero => simp [evl_one]
  | succ k ih => rw [pow_succ, evl_mul ht, ih, pow_succ]

end Feigenbaum
