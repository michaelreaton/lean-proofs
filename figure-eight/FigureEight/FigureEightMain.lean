import FigureEight.FigureEightCertAll
import FigureEight.FigureEightOrbit

/-!
# The figure-eight choreography of the three-body problem

`figure_eight_choreography`: there is a curve `x : ℝ → ℂ` of period `2π` such that three
bodies of mass `1` placed at `x(t)`, `x(t + 2π/3)`, `x(t + 4π/3)` move under Newton's law of
gravitation with `G = 1`, never collide, and `x` lies within `10⁻⁷` (uniformly in time) of the
explicit trigonometric polynomial `figureEightApprox` (81 Fourier modes `k = -40, …, 40`, of which
54 have a nonzero coefficient; the coefficients are rational before the rescaling by `3^{-1/6}`).
That polynomial approximates the figure eight found numerically by Moore (1993) and proved to
exist by Chenciner and Montgomery (2000); a computer-assisted proof is due to Kapela and
Zgliczyński (2003).

What is and is not stated: existence, period `2π` (not least period), Newton's equations for all
time, no collisions, and the uniform enclosure. The shape of the curve, its symmetries, its
identity with the variational minimiser, uniqueness and stability are not stated. Lagrange's
equilateral periodic orbit was formalised in Lean earlier by others (Physlib, November 2026); it
is excluded here by the enclosure, not by a separate clause.

The proof is computer-assisted: a Newton–Kantorovich contraction in the Fourier space
`ℓ¹(ℤ)`, with every inequality decided by the Lean kernel (`FigureEightCert*`).
-/

namespace FigureEight

open Complex Real Data

/-! ### Positivity of a finite Fourier series -/

/-- A lower bound for `Re (∑ l_i e^{i(o+i)t})`: the constant term minus the other weights. -/
def lpos : ℤ → List ℤ → ℤ
  | _, [] => 0
  | o, a :: l => (if o = 0 then a else -|a|) + lpos (o + 1) l

theorem re_ev_toL_ge (t : ℝ) : ∀ (o : ℤ) (l : List ℤ), (lpos o l : ℝ) ≤ (ev (toL o l) t).re := by
  intro o l
  induction l generalizing o with
  | nil => simp [lpos, toL_nil, ev_zero]
  | cons a l ih =>
    rw [toL_cons, ev_add, ev_smul, ev_e, Complex.add_re, lpos]
    push_cast
    refine add_le_add ?_ (ih (o + 1))
    split_ifs with h
    · subst h; simp [fe_zero]
    · have h1 : |((a : ℂ) * fe o t).re| ≤ |(a : ℝ)| := by
        calc |((a : ℂ) * fe o t).re| ≤ ‖(a : ℂ) * fe o t‖ := Complex.abs_re_le_norm _
          _ = |(a : ℝ)| := by
            rw [norm_mul, norm_fe, mul_one, Complex.norm_intCast]
      have h2 := neg_abs_le ((a : ℂ) * fe o t).re
      linarith

/-! ### The approximate figure eight -/

/-- Fourier coefficients of the approximation, `c_k` for `k = i - 40`, before the rescaling by
`3^{-1/6}`. -/
def approxCoeff (i : ℕ) : ℚ := (bL.2.getD i 0 : ℚ) / (((i : ℤ) - 40 : ℤ) * (4503599627564499 : ℚ))

/-- The explicit approximation `3^{-1/6} ∑_{k=-40}^{40} c_k e^{ikt}` of the figure eight. -/
noncomputable def figureEightApprox (t : ℝ) : ℂ :=
  (((3 : ℝ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) *
    ∑ i ∈ Finset.range 81, (approxCoeff i : ℂ) * Complex.exp ((((i : ℝ) - 40) * t : ℝ) * I)

theorem ev_cL_toL (t : ℝ) : ∀ (o : ℤ) (l : List ℤ), ev (cL (toL o l)) t =
    ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℝ) *
      (if o + i = 0 then (0 : ℝ) else 1 / ((o + i : ℤ) : ℝ)) : ℂ) * fe (o + i) t := by
  intro o l
  induction l generalizing o with
  | nil => simp [toL_nil, ev_zero]
  | cons a l ih =>
    rw [toL_cons, map_add, ev_add, ih, List.length_cons, Finset.sum_range_succ',
      add_comm (∑ i ∈ Finset.range l.length, _)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [map_smul, cL, dm_e, smul_smul, ev_smul, ev_e]
      simp only [List.getD_cons_zero, Nat.cast_zero, add_zero]
      push_cast
      ring
    · simp only [List.getD_cons_succ]
      have : o + ((i + 1 : ℕ) : ℤ) = o + 1 + (i : ℤ) := by push_cast; ring
      rw [this]

theorem ev_cL_sc (S : ℕ) (l : List ℤ) (hl : l.length = 81) (t : ℝ) :
    ev (cL (sc S 1 (-40, l))) t = ∑ i ∈ Finset.range 81,
      (((l.getD i 0 : ℚ) / (((i : ℤ) - 40 : ℤ) * (S : ℚ)) : ℚ) : ℂ) *
        Complex.exp ((((i : ℝ) - 40) * t : ℝ) * I) := by
  rw [sc, pow_one, map_smul, ev_smul, val, ev_cL_toL, hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fe
  have harg : ((((-40 + (i : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * I = ((((i : ℝ) - 40) * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg]
  split_ifs with h0
  · have : ((i : ℤ) - 40 : ℤ) = 0 := by omega
    rw [this]
    simp
  · have h0' : ((i : ℤ) - 40 : ℤ) ≠ 0 := by omega
    have h0r : (((i : ℤ) - 40 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0'
    push_cast at h0r ⊢
    have h0r' : (-40 + (i : ℝ)) ≠ 0 := by intro h; apply h0r; linarith
    field_simp
    ring

theorem lam_cube : ((3 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 3 * √3 = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow,
    ← Real.rpow_add (by norm_num)]
  norm_num

/-! ### The main theorem -/

theorem posOK : (((cert.nAb : ℚ) + cert.nAr) / cert.DEN * ((nr : ℚ) / dr) <
    (lpos cert.rL.1 cert.rL.2 : ℚ) / cert.S) := by decide +kernel

theorem closeOK : (((cert.nAb : ℚ) + cert.nAr) / cert.DEN * ((nr : ℚ) / dr) ≤ 1 / 10 ^ 7) := by
  decide +kernel

theorem bL_shape : bL.2.length = 81 ∧ cert.S = 4503599627564499 := by decide +kernel

theorem bb_eq : cert.bb = sc 4503599627564499 1 (-40, bL.2) := rfl

/-- **The figure-eight choreography.** There is a `2π`-periodic curve `x` in the plane `ℂ` such
that three unit masses at `q i t = x (t + 2π i / 3)` (`i = 0, 1, 2`) satisfy Newton's equations of
gravitation with `G = 1`, never collide, and `x` stays within `10⁻⁷` of `figureEightApprox`. -/
theorem figure_eight_choreography :
    ∃ x : ℝ → ℂ,
      (∀ t, x (t + 2 * π) = x t) ∧
      (∀ t, ‖x t - figureEightApprox t‖ ≤ 1 / 10 ^ 7) ∧
      (∀ (i j : Fin 3) (t : ℝ), i ≠ j →
        x (t + 2 * π * (i : ℕ) / 3) ≠ x (t + 2 * π * (j : ℕ) / 3)) ∧
      ∃ v : ℝ → ℂ, ∀ (i : Fin 3) (t : ℝ),
        HasDerivAt (fun s => x (s + 2 * π * (i : ℕ) / 3)) (v (t + 2 * π * (i : ℕ) / 3)) t ∧
        HasDerivAt (fun s => v (s + 2 * π * (i : ℕ) / 3))
          (∑ j ∈ Finset.univ.erase i,
            (x (t + 2 * π * (j : ℕ) / 3) - x (t + 2 * π * (i : ℕ) / 3)) /
              ((‖x (t + 2 * π * (j : ℕ) / 3) - x (t + 2 * π * (i : ℕ) / 3)‖ : ℂ) ^ 3)) t := by
  obtain ⟨b, ρ, hb, hρ, h1, h2⟩ := cert_zero cert nr dr passes
  set δ : ℝ := ((cert.nAb : ℝ) + cert.nAr) / cert.DEN * ((nr : ℝ) / dr) with hδ
  have hδq : δ = ((((cert.nAb : ℚ) + cert.nAr) / cert.DEN * ((nr : ℚ) / dr) : ℚ) : ℝ) := by
    rw [hδ]; push_cast; rfl
  obtain ⟨hshape2, hshape4⟩ := bL_shape
  -- positivity of ρ
  have hpos : ∀ t, 0 < (ev ρ t).re := by
    intro t
    have hS : (0 : ℝ) < cert.S := by rw [hshape4]; norm_num
    have hr : (ev cert.rb t).re ≥ (lpos cert.rL.1 cert.rL.2 : ℝ) / cert.S := by
      rw [Cert.rb, sc, ev_smul, pow_one]
      have := re_ev_toL_ge t cert.rL.1 cert.rL.2
      rw [show (((cert.S : ℝ)⁻¹ : ℝ) : ℂ) * ev (val cert.rL) t =
        ((cert.S : ℝ)⁻¹ : ℝ) • ev (val cert.rL) t by rw [Complex.real_smul], Complex.smul_re,
        smul_eq_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hd : |(ev (ρ - cert.rb) t).re| ≤ δ :=
      (Complex.abs_re_le_norm _).trans ((norm_ev_le _ _).trans hρ)
    have hp : δ < (lpos cert.rL.1 cert.rL.2 : ℝ) / cert.S := by
      rw [hδq]
      have := (Rat.cast_lt (K := ℝ)).mpr posOK
      push_cast at this ⊢
      exact this
    have hsplit : (ev ρ t).re = (ev cert.rb t).re + (ev (ρ - cert.rb) t).re := by
      rw [ev_sub, Complex.sub_re]; ring
    rw [hsplit]
    linarith [neg_abs_le (ev (ρ - cert.rb) t).re]
  obtain ⟨d1, d2, hnc⟩ := orbit_of_zero b ρ h1 h2 hpos
  set lam : ℝ := (3 : ℝ) ^ (-(1 / 6 : ℝ)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hl3 := lam_cube
  rw [← hlam] at hl3
  set y := orbit b with hy
  set x : ℝ → ℂ := fun t => (lam : ℂ) * y t with hx
  have hper : ∀ t, x (t + 2 * π) = x t := fun t => by simp only [hx, hy, orbit_periodic]
  -- forces scale
  have hscale : ∀ d : ℂ, (lam : ℂ) * ((√3 : ℝ) * (d / ((‖d‖ : ℂ) ^ 3))) =
      ((lam : ℂ) * d) / ((‖(lam : ℂ) * d‖ : ℂ) ^ 3) := by
    intro d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
    by_cases hd : d = 0
    · simp [hd]
    have hn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hd).ne'
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
    have hl3c : (lam : ℂ) ^ 3 * ((√3 : ℝ) : ℂ) = 1 := by exact_mod_cast hl3
    push_cast
    field_simp
    linear_combination hl3c
  -- the single-curve equation
  set v : ℝ → ℂ := fun t => (lam : ℂ) * (I * ev b t) with hv
  have hdx : ∀ t, HasDerivAt x (v t) t := fun t => (d1 t).const_mul _
  have hdv : ∀ t, HasDerivAt v
      ((x (t + 2 * π / 3) - x t) / ((‖x (t + 2 * π / 3) - x t‖ : ℂ) ^ 3) +
        (x (t - 2 * π / 3) - x t) / ((‖x (t - 2 * π / 3) - x t‖ : ℂ) ^ 3)) t := by
    intro t
    have := (d2 t).const_mul (lam : ℂ)
    convert this using 1
    have e1 : x (t + 2 * π / 3) - x t = (lam : ℂ) * (y (t + 2 * π / 3) - y t) := by
      simp only [hx]; ring
    have e2 : x (t - 2 * π / 3) - x t = (lam : ℂ) * (y (t - 2 * π / 3) - y t) := by
      simp only [hx]; ring
    rw [e1, e2, ← hscale, ← hscale]
    ring
  have hnc' : ∀ t, x (t + 2 * π / 3) ≠ x t := by
    intro t h
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
    exact hnc t (mul_left_cancel₀ hl h)
  have hX : ∀ (a c : ℝ) (n : ℤ), a = c + n * (2 * π) → x a = x c := by
    rintro a c n rfl
    exact (Function.Periodic.int_mul (show Function.Periodic x (2 * π) from hper) n) c
  have hN : ∀ (a c : ℝ) (n : ℤ), c = a + 2 * π / 3 + n * (2 * π) → x a ≠ x c := by
    intro a c n h hac
    exact hnc' a (by rw [hac, hX c (a + 2 * π / 3) n h])
  have hf : ∀ {a a' c c' : ℝ}, x a = x a' → x c = x c' →
      (x a - x c) / ((‖x a - x c‖ : ℂ) ^ 3) = (x a' - x c') / ((‖x a' - x c'‖ : ℂ) ^ 3) := by
    intro a a' c c' h1 h2; rw [h1, h2]
  refine ⟨x, hper, ?_, ?_, v, ?_⟩
  · -- closeness
    intro t
    have happ : figureEightApprox t = (lam : ℂ) * ev (cL cert.bb) t := by
      rw [figureEightApprox, ← hlam, bb_eq, ev_cL_sc _ _ hshape2]
      rfl
    rw [happ, hx]
    simp only
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, hy, orbit,
      ← ev_sub, ← map_sub]
    calc lam * ‖ev (cL (b - cert.bb)) t‖ ≤ 1 * ‖b - cert.bb‖ :=
          mul_le_mul hlam1 ((norm_ev_le _ _).trans (norm_dm_le _ _ _)) (norm_nonneg _) zero_le_one
      _ ≤ δ := by rw [one_mul]; exact hb
      _ ≤ 1 / 10 ^ 7 := by
          rw [hδq]
          have := (Rat.cast_le (K := ℝ)).mpr closeOK
          push_cast at this ⊢
          exact this
  · -- no collisions
    intro i j t hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first
      | exact absurd rfl hij
      | (exfalso; omega)
      | (refine hN _ _ 0 ?_; (try norm_num) <;> ring1)
      | (refine Ne.symm (hN _ _ 0 ?_); (try norm_num) <;> ring1)
      | (refine Ne.symm (hN _ _ (-1) ?_); (try norm_num) <;> ring1)
      | (refine hN _ _ (-1) ?_; (try norm_num) <;> ring1)
  · -- Newton's equations for each body
    intro i t
    refine ⟨(hdx _).comp_add_const t _, ?_⟩
    refine ((hdv _).comp_add_const t _).congr_deriv ?_
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl,
        show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
      refine congrArg₂ (· + ·) (hf (hX _ _ 0 ?_) rfl) (hf (hX _ _ (-1) ?_) rfl) <;>
        (try norm_num) <;> ring1
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl,
        show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
      refine (add_comm _ _).trans (congrArg₂ (· + ·) (hf (hX _ _ 0 ?_) (hX _ _ 0 ?_))
        (hf (hX _ _ 0 ?_) (hX _ _ 0 ?_))) <;> (try norm_num) <;> ring1
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl,
        show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
      refine congrArg₂ (· + ·) (hf (hX _ _ 1 ?_) (hX _ _ 0 ?_))
        (hf (hX _ _ 0 ?_) (hX _ _ 0 ?_)) <;> (try norm_num) <;> ring1
    · exact absurd hi (by omega)

end FigureEight
