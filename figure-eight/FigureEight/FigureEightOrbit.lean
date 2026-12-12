import FigureEight.FigureEightOperator

/-!
# From a zero of the coefficient equations to a three-body choreography

Let `(b, ρ)` solve `b = Ω(Ω b · ρ³)` and `ρ² · (Ω b · R(Ω b)) = 1` in `L`, with `Re ρ(t) > 0`.
With `c_k = b_k / k` and `y = ∑ c_k e^{ikt}`, the curve `y` is a choreography of the planar
three-body problem with `G m = √3` and period `2π`:
`y'' = √3 ∑_{j = ±1} (y(t + 2πj/3) - y(t)) / |y(t + 2πj/3) - y(t)|³`, and the bodies never
collide.
-/

namespace FigureEight

open Complex Real

/-! ### Derivatives of Fourier series -/

theorem hasDerivAt_fe (k : ℤ) (t : ℝ) : HasDerivAt (fe k) ((k : ℂ) * I * fe k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((((k : ℝ) * t : ℝ)) : ℂ)) (k : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul (k : ℝ)).ofReal_comp
    simpa using this
  have h2 := (h1.mul_const I).cexp
  have hfun : fe k = fun t : ℝ => Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * I) := rfl
  rw [hfun]
  convert h2 using 1
  ring

/-- Termwise differentiation: if `a'_k = k a_k` then `(ev a)' = i · ev a'`. -/
theorem hasDerivAt_ev (a a' : L) (h : ∀ k, a' k = k * a k) (t : ℝ) :
    HasDerivAt (ev a) (I * ev a' t) t := by
  have hd : ∀ (k : ℤ) (s : ℝ), HasDerivAt (fun s => (a k : ℂ) * fe k s)
      ((a k : ℂ) * ((k : ℂ) * I * fe k s)) s :=
    fun k s => (hasDerivAt_fe k s).const_mul _
  have hb : ∀ (k : ℤ) (s : ℝ), ‖(a k : ℂ) * ((k : ℂ) * I * fe k s)‖ ≤ |a' k| := by
    intro k s
    rw [h k, norm_mul, norm_mul, norm_mul, norm_fe, Complex.norm_I, Complex.norm_real,
      Complex.norm_intCast, Real.norm_eq_abs, abs_mul, mul_one, mul_one, mul_comm]
  have := hasDerivAt_tsum (summable_abs a') hd hb (summable_ev a t) t
  have hev : (fun z => ∑' k, (a k : ℂ) * fe k z) = ev a := rfl
  rw [hev] at this
  convert this using 1
  unfold ev
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [h k]
  push_cast
  ring

/-! ### The sign pattern of `sin (k π / 3)` -/

theorem sig_emod (k : ℤ) : sig k = sig (k % 6) := by
  unfold sig
  rw [Int.emod_emod_of_dvd k (dvd_refl 6)]

theorem sin_sig (k : ℤ) : Real.sin (k * π / 3) = √3 / 2 * sig k := by
  have hk : (k : ℝ) * π / 3 = ((k % 6 : ℤ) : ℝ) * π / 3 + ((k / 6 : ℤ) : ℝ) * (2 * π) := by
    have h : (k : ℝ) = ((k % 6 : ℤ) : ℝ) + 6 * ((k / 6 : ℤ) : ℝ) := by
      have : k = k % 6 + 6 * (k / 6) := by omega
      exact_mod_cast this
    rw [h]
    ring
  rw [hk, Real.sin_add_int_mul_two_pi, sig_emod]
  have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  have s2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rcases h6 with h | h | h | h | h | h <;> rw [h]
  · simp [show sig 0 = 0 by decide]
  · simp [show sig 1 = 1 by decide, Real.sin_pi_div_three]
  · simp [show sig 2 = 1 by decide, s2]
  · simp [show sig 3 = 0 by decide, mul_div_cancel_left₀]
  · rw [show sig 4 = -1 by decide, show ((4 : ℤ) : ℝ) * π / 3 = π / 3 + π by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
    push_cast; ring
  · rw [show sig 5 = -1 by decide, show ((5 : ℤ) : ℝ) * π / 3 = 2 * π / 3 + π by push_cast; ring,
      Real.sin_add_pi, s2]
    push_cast; ring

theorem fe_shift_diff (k : ℤ) (t : ℝ) :
    fe k (t + π / 3) - fe k (t - π / 3) = I * (√3 : ℝ) * (sig k : ℝ) * fe k t := by
  have e1 : fe k (t + π / 3) = fe k t * Complex.exp ((((k : ℝ) * (π / 3) : ℝ) : ℂ) * I) := by
    unfold fe; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : fe k (t - π / 3) = fe k t * Complex.exp (((-((k : ℝ) * (π / 3)) : ℝ) : ℂ) * I) := by
    unfold fe; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have key : Complex.exp ((((k : ℝ) * (π / 3) : ℝ) : ℂ) * I) -
      Complex.exp (((-((k : ℝ) * (π / 3)) : ℝ) : ℂ) * I) =
      2 * (Real.sin (k * π / 3) : ℂ) * I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (k : ℝ) * (π / 3) = k * π / 3 by ring]
    push_cast
    ring
  rw [e1, e2, ← mul_sub, key, sin_sig]
  push_cast
  ring

/-- The difference operator `y(t + π/3) - y(t - π/3)` is the multiplier `i √3 σ`. -/
theorem ev_shift_diff (a : L) (t : ℝ) :
    ev a (t + π / 3) - ev a (t - π / 3) = I * (√3 : ℝ) * ev (sigL a) t := by
  unfold ev
  rw [← (summable_ev a _).tsum_sub (summable_ev a _), ← tsum_mul_left]
  congr 1
  funext k
  rw [← mul_sub, fe_shift_diff, sigL, dm_apply]
  push_cast
  ring

/-! ### Coefficients of the curve -/

theorem inv_int_abs_le (k : ℤ) : |(if k = 0 then (0 : ℝ) else 1 / (k : ℝ))| ≤ 1 := by
  split_ifs with hk
  · simp
  · rw [abs_div, abs_one]
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk
    exact div_le_one_of_le₀ this (abs_nonneg _)

/-- Division of the coefficients by `k`: `c_k = b_k / k`, `c_0 = 0`. -/
noncomputable def cL : L →L[ℝ] L := dm (fun k => if k = 0 then 0 else 1 / (k : ℝ)) inv_int_abs_le

theorem cL_apply (a : L) (k : ℤ) :
    cL a k = (if k = 0 then (0 : ℝ) else 1 / (k : ℝ)) * a k := rfl

theorem sigL_apply (a : L) (k : ℤ) : sigL a k = (sig k : ℝ) * a k := rfl

theorem omL_apply (a : L) (k : ℤ) : omL a k = om k * a k := rfl

theorem sigL_cL (a : L) : sigL (cL a) = omL a := by
  ext k
  rw [sigL_apply, cL_apply, omL_apply, om]
  split_ifs with hk
  · subst hk; simp [sig_zero]
  · ring

/-! ### Square roots of positive reals with positive real part -/

theorem eq_sqrt_of_sq {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (hz : z ^ 2 = c) (hre : 0 < z.re) :
    z = (√c : ℝ) := by
  have h : (z - (√c : ℝ)) * (z + (√c : ℝ)) = 0 := by
    have : ((√c : ℝ) : ℂ) ^ 2 = c := by exact_mod_cast Real.sq_sqrt hc
    linear_combination hz - this
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [Real.sqrt_nonneg c]

/-! ### The choreography -/

/-- The orbit: `y(t) = ∑ (b_k / k) e^{ikt}`. -/
noncomputable def orbit (b : L) (t : ℝ) : ℂ := ev (cL b) t

theorem orbit_periodic (b : L) (t : ℝ) : orbit b (t + 2 * π) = orbit b t := by
  unfold orbit ev
  congr 1
  funext k
  congr 1
  unfold fe
  rw [show (((k : ℝ) * (t + 2 * π) : ℝ) : ℂ) * I = (((k : ℝ) * t : ℝ) : ℂ) * I +
    (k : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

theorem orbit_diff (b : L) (s : ℝ) :
    orbit b (s + π / 3) - orbit b (s - π / 3) = I * (√3 : ℝ) * ev (omL b) s := by
  unfold orbit
  rw [ev_shift_diff, sigL_cL]

/-- Main analytic step: a zero of the coefficient equations is a collision-free choreography. -/
theorem orbit_of_zero (b ρ : L) (h1 : b = omL (omL b * ρ ^ 3))
    (h2 : ρ ^ 2 * (omL b * R (omL b)) = 1) (hpos : ∀ t, 0 < (ev ρ t).re) :
    (∀ t, HasDerivAt (orbit b) (I * ev b t) t) ∧
    (∀ t, HasDerivAt (fun s => I * ev b s)
      ((√3 : ℝ) * ((orbit b (t + 2 * π / 3) - orbit b t) /
          ((‖orbit b (t + 2 * π / 3) - orbit b t‖ : ℂ) ^ 3) +
        (orbit b (t - 2 * π / 3) - orbit b t) /
          ((‖orbit b (t - 2 * π / 3) - orbit b t‖ : ℂ) ^ 3))) t) ∧
    (∀ t, orbit b (t + 2 * π / 3) ≠ orbit b t) := by
  set E := omL b with hE
  set G := E * ρ ^ 3 with hG
  have hb0 : b 0 = 0 := by rw [h1, omL_apply, om_zero, zero_mul]
  -- first derivative
  have d1 : ∀ t, HasDerivAt (orbit b) (I * ev b t) t := by
    intro t
    refine hasDerivAt_ev (cL b) b (fun k => ?_) t
    rw [cL_apply]
    split_ifs with hk
    · subst hk; simp [hb0]
    · field_simp
  -- second derivative
  have hbk : ∀ k, sigL G k = k * b k := by
    intro k
    conv_rhs => rw [h1]
    rw [sigL_apply, omL_apply, om]
    by_cases hk : k = 0
    · subst hk; simp [sig_zero]
    · field_simp
  have d2 : ∀ t, HasDerivAt (fun s => I * ev b s) (-ev (sigL G) t) t := by
    intro t
    have := (hasDerivAt_ev b (sigL G) hbk t).const_mul I
    convert this using 1
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  -- pointwise facts
  have hρ : ∀ s, ev E s ≠ 0 ∧ ev ρ s = ((‖ev E s‖⁻¹ : ℝ) : ℂ) := by
    intro s
    have h2s := congrArg (fun a => ev a s) h2
    simp only [ev_mul, ev_pow, ev_R, ev_neg_arg, ev_one] at h2s
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2s
    have hne : ev E s ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h2s
      simp at h2s
    have hn : 0 < ‖ev E s‖ := norm_pos_iff.mpr hne
    refine ⟨hne, ?_⟩
    have hn' : (‖ev E s‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsq : ev ρ s ^ 2 = ((‖ev E s‖ ^ 2)⁻¹ : ℝ) := by
      push_cast at h2s ⊢
      field_simp
      linear_combination h2s
    rw [eq_sqrt_of_sq (by positivity) hsq (hpos s), Real.sqrt_inv, Real.sqrt_sq hn.le]
  have hGs : ∀ s, ev G s = ev E s / ((‖ev E s‖ : ℂ) ^ 3) := by
    intro s
    rw [hG, ev_mul, ev_pow, (hρ s).2]
    push_cast
    field_simp
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h3ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √3 := by positivity
    exact_mod_cast this.ne'
  -- the bodies at t ± 2π/3
  have dp : ∀ t, orbit b (t + 2 * π / 3) - orbit b t = I * (√3 : ℝ) * ev E (t + π / 3) := by
    intro t
    rw [← orbit_diff]
    congr 2 <;> ring
  have dm' : ∀ t, orbit b (t - 2 * π / 3) - orbit b t = -(I * (√3 : ℝ) * ev E (t - π / 3)) := by
    intro t
    rw [← orbit_diff]
    rw [neg_sub]
    congr 2 <;> ring
  have hnorm : ∀ s, ‖I * (√3 : ℝ) * ev E s‖ = √3 * ‖ev E s‖ := by
    intro s
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨d1, fun t => ?_, fun t => ?_⟩
  · convert d2 t using 1
    rw [dp, dm', norm_neg, hnorm, hnorm]
    have hsd := ev_shift_diff G t
    have hGp := hGs (t + π / 3)
    have hGm := hGs (t - π / 3)
    have ne1 := (hρ (t + π / 3)).1
    have ne2 := (hρ (t - π / 3)).1
    have n1 : (‖ev E (t + π / 3)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ne1).ne'
    have n2 : (‖ev E (t - π / 3)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ne2).ne'
    have hsev : ev (sigL G) t = (ev G (t + π / 3) - ev G (t - π / 3)) / (I * (√3 : ℝ)) := by
      rw [hsd]; field_simp
    rw [hsev, hGp, hGm]
    push_cast
    generalize ev E (t + π / 3) = u at n1 ⊢
    generalize ev E (t - π / 3) = v at n2 ⊢
    generalize (‖u‖ : ℂ) = nu at n1 ⊢
    generalize (‖v‖ : ℂ) = nv at n2 ⊢
    field_simp
    linear_combination (u * nv ^ 3 - nu ^ 3 * v) * Complex.I_sq
  · rw [Ne, ← sub_eq_zero, dp]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero h3ne) (hρ _).1

end FigureEight
