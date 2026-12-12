import Mathlib

/-!
# The Wiener algebra `ℓ¹(ℤ, ℝ)` of absolutely convergent Fourier series

`L = ℓ¹(ℤ, ℝ)`. An element `a` stands for the `2π`-periodic function
`ev a t = ∑ₖ a k · exp (i k t)`. The product is convolution; `ev` turns it into the pointwise
product (`ev_mul`), and `ev` is injective (`ev_injective`, by Mathlib's uniqueness of Fourier
coefficients), so the ring laws follow from those of `ℂ`. The norm `‖a‖ = ∑ |a k|` is
submultiplicative.

Also: the reflection `R` (`k ↦ -k`, which is complex conjugation for real coefficients), bounded
diagonal multipliers, and the column bound for operators on `ℓ¹`.

This is the function space for the kernel-checked existence proof of the figure-eight
choreography of the three-body problem (`FigureEight/FigureEightMain.lean`).
-/

namespace FigureEight

open scoped ENNReal BigOperators
open Complex Real

/-- Absolutely summable real sequences indexed by `ℤ`. -/
abbrev L : Type := lp (fun _ : ℤ => ℝ) 1

theorem summable_abs (a : L) : Summable fun n => |a n| := by
  have h := (lp.memℓp a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa using h

theorem norm_eq (a : L) : ‖a‖ = ∑' n, |a n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

theorem abs_apply_le (a : L) (n : ℤ) : |a n| ≤ ‖a‖ := by
  have := lp.norm_apply_le_norm (p := 1) (by norm_num) a n
  simpa using this

/-! ### Fourier modes and evaluation -/

/-- The Fourier mode `t ↦ exp (i k t)`. -/
noncomputable def fe (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * I)

theorem norm_fe (k : ℤ) (t : ℝ) : ‖fe k t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem fe_add (k l : ℤ) (t : ℝ) : fe (k + l) t = fe k t * fe l t := by
  unfold fe
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fe_zero (t : ℝ) : fe 0 t = 1 := by simp [fe]

/-- The function represented by a coefficient sequence. -/
noncomputable def ev (a : L) (t : ℝ) : ℂ := ∑' k, (a k : ℂ) * fe k t

theorem summable_ev_norm (a : L) (t : ℝ) : Summable fun k => ‖(a k : ℂ) * fe k t‖ := by
  simpa [norm_fe] using summable_abs a

theorem summable_ev (a : L) (t : ℝ) : Summable fun k => (a k : ℂ) * fe k t :=
  (summable_ev_norm a t).of_norm

theorem norm_ev_le (a : L) (t : ℝ) : ‖ev a t‖ ≤ ‖a‖ := by
  unfold ev
  refine (norm_tsum_le_tsum_norm (summable_ev_norm a t)).trans_eq ?_
  rw [norm_eq]
  congr 1
  funext k
  simp [norm_fe]

theorem ev_add (a b : L) (t : ℝ) : ev (a + b) t = ev a t + ev b t := by
  unfold ev
  rw [← (summable_ev a t).tsum_add (summable_ev b t)]
  congr 1
  funext k
  simp [add_mul]

theorem ev_smul (r : ℝ) (a : L) (t : ℝ) : ev (r • a) t = r * ev a t := by
  unfold ev
  rw [← tsum_mul_left]
  congr 1
  funext k
  simp [mul_assoc]

theorem ev_neg (a : L) (t : ℝ) : ev (-a) t = -ev a t := by
  have h := ev_smul (-1) a t
  simpa using h

theorem ev_sub (a b : L) (t : ℝ) : ev (a - b) t = ev a t - ev b t := by
  rw [sub_eq_add_neg, ev_add, ev_neg, ← sub_eq_add_neg]

theorem ev_zero (t : ℝ) : ev 0 t = 0 := by simp [ev]

/-- Uniqueness of Fourier coefficients: a sequence whose function vanishes is zero. -/
theorem ev_eq_zero {a : L} (h : ∀ t, ev a t = 0) : a = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  set c : ℤ → ℂ := fun k => (a k : ℂ) with hc_def
  have hc : Summable fun k => ‖c k‖ := by simpa [c] using summable_abs a
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : (fun x : AddCircle (2 * π) => ∑' i, fourier i x • c i) = fun _ => 0 := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have key : ∀ i : ℤ, fourier i (t : AddCircle (2 * π)) • c i = (a i : ℂ) * fe i t := by
      intro i
      rw [fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 1
      unfold fe
      congr 1
      push_cast
      field_simp
    change ∑' i, fourier i (t : AddCircle (2 * π)) • c i = 0
    simp only [key]
    exact h t
  have h2 := fourierCoeff_tsum_fourier_smul (T := 2 * π) hc
  rw [hf] at h2
  apply lp.ext
  funext k
  have h3 := congrFun h2 k
  have h4 : fourierCoeff (fun _ : AddCircle (2 * π) => (0 : ℂ)) k = 0 := by
    simp [fourierCoeff]
  rw [h4] at h3
  have h5 : ((a k : ℝ) : ℂ) = 0 := h3.symm
  have h6 : a k = 0 := by exact_mod_cast h5
  rw [h6]
  rfl

theorem ev_injective {a b : L} (h : ∀ t, ev a t = ev b t) : a = b := by
  have : a - b = 0 := ev_eq_zero fun t => by rw [ev_sub, h t, sub_self]
  exact sub_eq_zero.mp this

/-! ### Convolution -/

/-- The shear `(n, k) ↦ (k, n - k)`. -/
def shearE : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by simp
  right_inv q := by simp

theorem summable_prod_abs (a b : L) : Summable fun p : ℤ × ℤ => |a p.1| * |b p.2| :=
  (summable_abs a).mul_of_nonneg (summable_abs b) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)

theorem summable_shear_abs (a b : L) : Summable fun p : ℤ × ℤ => |a p.2| * |b (p.1 - p.2)| := by
  have h := (shearE.summable_iff (f := fun p : ℤ × ℤ => |a p.1| * |b p.2|)).mpr
    (summable_prod_abs a b)
  exact h

theorem shear_facts (a b : L) :
    (∀ n, Summable fun k => |a k| * |b (n - k)|) ∧
      Summable fun n => ∑' k, |a k| * |b (n - k)| :=
  (summable_prod_of_nonneg (fun p => by positivity)).mp (summable_shear_abs a b)

/-- Convolution of two sequences. -/
noncomputable def convF (a b : ℤ → ℝ) (n : ℤ) : ℝ := ∑' k, a k * b (n - k)

theorem abs_convF_le (a b : L) (n : ℤ) :
    |convF (fun n => a n) (fun n => b n) n| ≤ ∑' k, |a k| * |b (n - k)| := by
  have hs : Summable fun k => ‖a k * b (n - k)‖ := by
    simpa [abs_mul] using (shear_facts a b).1 n
  unfold convF
  have := norm_tsum_le_tsum_norm hs
  simpa [abs_mul] using this

theorem convF_memℓp (a b : L) : Memℓp (convF (fun n => a n) (fun n => b n)) 1 := by
  apply memℓp_gen
  have h : Summable fun n => ‖convF (fun n => a n) (fun n => b n) n‖ := by
    refine (shear_facts a b).2.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact abs_convF_le a b n
  simpa using h

noncomputable instance instMulL : Mul L :=
  ⟨fun a b => ⟨convF (fun n => a n) (fun n => b n), convF_memℓp a b⟩⟩

theorem mul_apply (a b : L) (n : ℤ) : (a * b) n = ∑' k, a k * b (n - k) := rfl

theorem ev_mul (a b : L) (t : ℝ) : ev (a * b) t = ev a t * ev b t := by
  unfold ev
  rw [tsum_mul_tsum_of_summable_norm (summable_ev_norm a t) (summable_ev_norm b t)]
  rw [← shearE.tsum_eq]
  have hsum : Summable fun p : ℤ × ℤ =>
      (a (shearE p).1 : ℂ) * fe (shearE p).1 t * ((b (shearE p).2 : ℂ) * fe (shearE p).2 t) := by
    apply Summable.of_norm
    refine (summable_shear_abs a b).congr (fun p => ?_)
    simp [shearE, norm_fe]
  rw [hsum.tsum_prod' (fun n => hsum.prod_factor n)]
  congr 1
  funext n
  simp only [shearE, Equiv.coe_fn_mk, mul_apply]
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1
  funext k
  have hfe : fe k t * fe (n - k) t = fe n t := by
    rw [← fe_add]
    congr 1
    ring
  rw [← hfe]
  push_cast
  ring

/-! ### Singletons, the unit, the ring structure -/

/-- A single entry `r` at index `k`. -/
noncomputable def sg (k : ℤ) (r : ℝ) : L := lp.single (E := fun _ : ℤ => ℝ) 1 k r

theorem sg_apply (k : ℤ) (r : ℝ) (n : ℤ) : sg k r n = if n = k then r else 0 := by
  unfold sg
  rw [lp.single_apply]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

theorem norm_sg (k : ℤ) (r : ℝ) : ‖sg k r‖ = |r| := by
  unfold sg
  rw [lp.norm_single (by norm_num)]
  simp

theorem ev_sg (k : ℤ) (r : ℝ) (t : ℝ) : ev (sg k r) t = r * fe k t := by
  unfold ev
  rw [tsum_eq_single k]
  · simp [sg_apply]
  · intro j hj
    simp [sg_apply, hj]

noncomputable instance instOneL : One L := ⟨sg 0 1⟩

theorem one_eq_sg : (1 : L) = sg 0 1 := rfl

theorem ev_one (t : ℝ) : ev 1 t = 1 := by
  rw [one_eq_sg, ev_sg, fe_zero]
  simp

noncomputable instance instCommRingL : CommRing L :=
  { (inferInstance : AddCommGroup L) with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b c => ev_injective fun t => by
      simp only [ev_mul, ev_add]; ring
    right_distrib := fun a b c => ev_injective fun t => by
      simp only [ev_mul, ev_add]; ring
    zero_mul := fun a => ev_injective fun t => by simp only [ev_mul, ev_zero]; ring
    mul_zero := fun a => ev_injective fun t => by simp only [ev_mul, ev_zero]; ring
    mul_assoc := fun a b c => ev_injective fun t => by simp only [ev_mul]; ring
    one_mul := fun a => ev_injective fun t => by simp only [ev_mul, ev_one]; ring
    mul_one := fun a => ev_injective fun t => by simp only [ev_mul, ev_one]; ring
    mul_comm := fun a b => ev_injective fun t => by simp only [ev_mul]; ring }

theorem ev_pow (a : L) (n : ℕ) (t : ℝ) : ev (a ^ n) t = ev a t ^ n := by
  induction n with
  | zero => simp [ev_one]
  | succ n ih => rw [pow_succ, ev_mul, ih, pow_succ]

theorem norm_mul_le_L (a b : L) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  have hS := summable_shear_abs a b
  have h := shear_facts a b
  rw [norm_eq, norm_eq, norm_eq]
  have e1 : (∑' n, |a n|) * (∑' n, |b n|) = ∑' p : ℤ × ℤ, |a p.1| * |b p.2| :=
    tsum_mul_tsum_of_summable_norm (by simpa using summable_abs a) (by simpa using summable_abs b)
  have e2 : ∑' p : ℤ × ℤ, |a p.1| * |b p.2| = ∑' n, ∑' k, |a k| * |b (n - k)| := by
    rw [← shearE.tsum_eq]
    exact hS.tsum_prod' h.1
  rw [e1, e2]
  refine (summable_abs (a * b)).tsum_le_tsum (fun n => ?_) h.2
  exact abs_convF_le a b n

noncomputable instance instNormedCommRingL : NormedCommRing L :=
  { (inferInstance : NormedAddCommGroup L), instCommRingL with
    norm_mul_le := norm_mul_le_L }

noncomputable instance instAlgebraL : Algebra ℝ L :=
  Algebra.ofModule
    (fun r a b => ev_injective fun t => by simp only [ev_mul, ev_smul]; ring)
    (fun r a b => ev_injective fun t => by simp only [ev_mul, ev_smul]; ring)

noncomputable instance instNormedAlgebraL : NormedAlgebra ℝ L := ⟨fun r a => norm_smul_le r a⟩

instance instNormOneClassL : NormOneClass L :=
  ⟨by rw [one_eq_sg, norm_sg]; simp⟩

/-! ### The basis -/

/-- The basis vector at index `k` (the mode `exp (i k t)`). -/
noncomputable def e (k : ℤ) : L := sg k 1

theorem e_apply (k n : ℤ) : e k n = if n = k then 1 else 0 := sg_apply k 1 n

theorem norm_e (k : ℤ) : ‖e k‖ = 1 := by
  unfold e
  rw [norm_sg]
  simp

theorem ev_e (k : ℤ) (t : ℝ) : ev (e k) t = fe k t := by
  unfold e
  rw [ev_sg]
  simp

theorem e_zero : e 0 = 1 := rfl

theorem e_mul_e (k l : ℤ) : e k * e l = e (k + l) :=
  ev_injective fun t => by rw [ev_mul, ev_e, ev_e, ev_e, fe_add]

theorem smul_apply (r : ℝ) (a : L) (n : ℤ) : (r • a) n = r * a n := by
  simp

theorem sg_eq_smul_e (k : ℤ) (r : ℝ) : sg k r = r • e k := by
  apply lp.ext
  funext n
  change sg k r n = (r • e k) n
  rw [smul_apply, e_apply, sg_apply]
  by_cases h : n = k
  · simp [h]
  · simp [h]

theorem single_eq_smul_e (k : ℤ) (r : ℝ) :
    lp.single (E := fun _ : ℤ => ℝ) 1 k r = r • e k := sg_eq_smul_e k r

/-- Every element is the sum of its coordinates times the basis vectors. -/
theorem hasSum_basis (a : L) : HasSum (fun k => a k • e k) a := by
  have h := lp.hasSum_single (p := 1) (E := fun _ : ℤ => ℝ) (by norm_num) a
  simpa [single_eq_smul_e] using h

/-- Column bound: in `ℓ¹` a bounded linear map is bounded by its values on the basis. -/
theorem opNorm_le_of_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : L →L[ℝ] E) (κ : ℝ) (h : ∀ k, ‖M (e k)‖ ≤ κ) (a : L) : ‖M a‖ ≤ κ * ‖a‖ := by
  have h1 : HasSum (fun k => M (a k • e k)) (M a) := (hasSum_basis a).mapL M
  have h2 : HasSum (fun k => κ * |a k|) (κ * ‖a‖) := by
    rw [norm_eq]
    exact (summable_abs a).hasSum.mul_left κ
  refine h1.norm_le_of_bounded h2 fun k => ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)

/-! ### Bounded diagonal multipliers -/

theorem dm_memℓp (w : ℤ → ℝ) (hw : ∀ k, |w k| ≤ 1) (a : L) :
    Memℓp (fun k => w k * a k) 1 := by
  apply memℓp_gen
  have h : Summable fun k => ‖w k * a k‖ := by
    refine (summable_abs a).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw k)
  simpa using h

/-- Coordinatewise multiplication by a sequence bounded by `1`. -/
noncomputable def dm (w : ℤ → ℝ) (hw : ∀ k, |w k| ≤ 1) : L →L[ℝ] L :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => w k * a k, dm_memℓp w hw a⟩
      map_add' := fun a b => by
        apply lp.ext; funext k
        change w k * (a + b) k = w k * a k + w k * b k
        simp [mul_add]
      map_smul' := fun r a => by
        apply lp.ext; funext k
        change w k * (r • a) k = (r • (⟨fun k => w k * a k, dm_memℓp w hw a⟩ : L)) k
        simp only [smul_apply]
        change w k * (r * a k) = r * (w k * a k)
        ring }
    1 (fun a => by
      rw [one_mul, norm_eq, norm_eq]
      refine (summable_abs _).tsum_le_tsum (fun k => ?_) (summable_abs a)
      change |w k * a k| ≤ |a k|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw k))

theorem dm_apply (w : ℤ → ℝ) (hw : ∀ k, |w k| ≤ 1) (a : L) (k : ℤ) :
    dm w hw a k = w k * a k := rfl

theorem norm_dm_le (w : ℤ → ℝ) (hw : ∀ k, |w k| ≤ 1) (a : L) : ‖dm w hw a‖ ≤ ‖a‖ := by
  rw [norm_eq, norm_eq]
  refine (summable_abs _).tsum_le_tsum (fun k => ?_) (summable_abs a)
  rw [dm_apply, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw k)

theorem dm_e (w : ℤ → ℝ) (hw : ∀ k, |w k| ≤ 1) (k : ℤ) : dm w hw (e k) = w k • e k := by
  apply lp.ext
  funext n
  rw [dm_apply, smul_apply, e_apply]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

/-! ### Reflection `k ↦ -k` -/

theorem refl_memℓp (a : L) : Memℓp (fun k => a (-k)) 1 := by
  apply memℓp_gen
  have h : Summable fun k => |a (-k)| :=
    (Equiv.neg ℤ).summable_iff (f := fun k => |a k|) |>.mpr (summable_abs a)
  simpa using h

/-- The reflection `(R a) k = a (-k)`. -/
noncomputable def R (a : L) : L := ⟨fun k => a (-k), refl_memℓp a⟩

theorem R_apply (a : L) (k : ℤ) : R a k = a (-k) := rfl

theorem norm_R (a : L) : ‖R a‖ = ‖a‖ := by
  rw [norm_eq, norm_eq]
  exact (Equiv.neg ℤ).tsum_eq (fun k => |a k|)

theorem fe_neg_arg (k : ℤ) (t : ℝ) : fe (-k) t = fe k (-t) := by
  unfold fe
  congr 2
  push_cast
  ring

theorem ev_R (a : L) (t : ℝ) : ev (R a) t = ev a (-t) := by
  unfold ev
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.neg_apply, R_apply, neg_neg]
  rw [fe_neg_arg]

theorem R_add (a b : L) : R (a + b) = R a + R b := by
  apply lp.ext; funext k; rfl

theorem R_smul (r : ℝ) (a : L) : R (r • a) = r • R a := by
  apply lp.ext; funext k; rfl

theorem R_mul (a b : L) : R (a * b) = R a * R b :=
  ev_injective fun t => by rw [ev_R, ev_mul, ev_mul, ev_R, ev_R]

theorem R_one : R 1 = 1 := ev_injective fun t => by rw [ev_R, ev_one, ev_one]

theorem R_e (k : ℤ) : R (e k) = e (-k) := ev_injective fun t => by
  rw [ev_R, ev_e, ev_e, fe_neg_arg]

theorem R_sub (a b : L) : R (a - b) = R a - R b := by
  apply lp.ext; funext k; rfl

theorem R_zero : R 0 = 0 := by
  apply lp.ext; funext k; rfl

/-- `R` as a continuous linear map. -/
noncomputable def RL : L →L[ℝ] L :=
  LinearMap.mkContinuous
    { toFun := R
      map_add' := R_add
      map_smul' := R_smul }
    1 (fun a => by rw [one_mul]; exact (norm_R a).le)

theorem RL_apply (a : L) : RL a = R a := rfl

/-- For real coefficients the reflection is complex conjugation. -/
theorem ev_neg_arg (a : L) (t : ℝ) : ev a (-t) = (starRingEnd ℂ) (ev a t) := by
  unfold ev
  rw [Complex.conj_tsum]
  congr 1
  funext k
  rw [map_mul, Complex.conj_ofReal]
  unfold fe
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

end FigureEight
