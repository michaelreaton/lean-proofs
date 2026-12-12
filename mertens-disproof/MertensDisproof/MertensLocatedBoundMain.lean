module

public import MertensDisproof.MertensLocatedBoundPoles
public import MertensDisproof.MertensLocatedBoundZeta

@[expose] public section

/-!
# The located bound from zero data in a thin strip

`located_generic` turns the following data into an explicit `x ≤ e^U` with `|M(x)| > √x`:

* a symmetric finite set `Q` of simple zeros `1/2 + iγ`, with `1/2 ≤ |γ| ≤ T - 1/2`;
* a lower bound for `ζ` on the rectangle `1/2 - δ' ≤ Re s ≤ 1/2 + a`, `|Im s| ≤ T`:
  `|ζ(s)| ≥ m₀` or `|ζ(s)| ≥ |s - ρ| / K` for some `ρ` in `Q`;
* a bound `R` for the sum of the residues of `1/(sζ(s))` at `Q`;
* the numerical inequality `hmain`.

It chains the stopped Fejér criterion (`MertensLocatedBoundStopped`), the decomposition of the
spectral mean into pole terms (`MertensLocatedBoundPoles`) and the contour bound for the
regular part (`MertensLocatedBoundContour`).
-/

namespace MertensDisproof.MertensLocatedBound

open Complex MeasureTheory Set Filter Topology MertensDisproof

theorem norm_Phi_le {Q : Finset ℝ} {s : ℂ} {c d R : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hs : 1 / 4 ≤ ‖s‖) (hz : c ≤ ‖riemannZeta s‖) (hdist : ∀ γ ∈ Q, d ≤ ‖s - rho γ‖)
    (hR : ∑ γ ∈ Q, ‖res γ‖ ≤ R) : ‖Phi Q s‖ ≤ 4 / c + R / d := by
  unfold Phi polePart
  have h1 : ‖1 / (s * riemannZeta s)‖ ≤ 4 / c := by
    have hm := mul_le_mul hs hz hc.le (by linarith)
    rw [norm_div, norm_one, norm_mul, div_le_div_iff₀ (by nlinarith) hc]
    nlinarith
  have h2 : ‖∑ γ ∈ Q, res γ / (s - rho γ)‖ ≤ R / d := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ γ ∈ Q, ‖res γ / (s - rho γ)‖ ≤ ∑ γ ∈ Q, ‖res γ‖ / d :=
          Finset.sum_le_sum fun γ hγ => by
            rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hdist γ hγ)
      _ = (∑ γ ∈ Q, ‖res γ‖) / d := by rw [Finset.sum_div]
      _ ≤ R / d := div_le_div_of_nonneg_right hR hd.le
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem re_le_norm_sub_rho (s : ℂ) (γ : ℝ) : |s.re - 1 / 2| ≤ ‖s - rho γ‖ := by
  have h := Complex.abs_re_le_norm (s - rho γ)
  rwa [sub_re, rho_re] at h

theorem im_le_norm_sub_rho (s : ℂ) (γ : ℝ) : |s.im - γ| ≤ ‖s - rho γ‖ := by
  have h := Complex.abs_im_le_norm (s - rho γ)
  rwa [sub_im, rho_im] at h

theorem located_generic {Q : Finset ℝ} {T a δ' Y U K R m0 : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hδ : 0 < δ') (haδ : a + δ' ≤ T) (ha4 : a ≤ 1 / 4)
    (hδ4 : δ' ≤ 1 / 4) (hY : 0 < Y) (hU : 0 ≤ U) (hK : 0 < K) (hm0 : 0 < m0)
    (hmK : a / K ≤ m0) (hmK' : δ' / K ≤ m0) (hm2 : m0 ≤ 1 / (2 * K))
    (hsymm : ∀ γ ∈ Q, -γ ∈ Q) (hQm : ∀ γ ∈ Q, 1 / 2 ≤ |γ| ∧ |γ| ≤ T - 1 / 2)
    (hzero : ∀ γ ∈ Q, riemannZeta (rho γ) = 0)
    (hsimple : ∀ γ ∈ Q, deriv riemannZeta (rho γ) ≠ 0)
    (hstrip : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T →
      m0 ≤ ‖riemannZeta s‖ ∨ ∃ γ ∈ Q, ‖s - rho γ‖ ≤ K * ‖riemannZeta s‖)
    (hR : ∑ γ ∈ Q, ‖res γ‖ ≤ R)
    (hmain : 1 + T / Real.pi * (((5 * U + 1) ^ (1 - a) * (10 * Real.exp (-(U / 2))) ^ a) *
        (8 * (T + 2) ^ 3 * K / a)) <
      (Ssum (tri T) Q Y).re - R * (2 * a * Y + 6 / (Real.pi * T * Y)) -
        1 / Real.pi * (3 * T * Real.exp (-((a + δ') * Y)) * ((4 * K + R) / δ') +
          6 * (a + δ') * (4 / m0 + 2 * R))) :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ Real.exp U ∧ √x < |(mertens x : ℝ)| := by
  -- lower bound for `ζ` at points at distance `≥ d` from every listed zero
  have hlow : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T →
      ∀ d : ℝ, (∀ γ ∈ Q, d ≤ ‖s - rho γ‖) → min m0 (d / K) ≤ ‖riemannZeta s‖ := by
    intro s h1 h2 h3 d hd
    rcases hstrip s h1 h2 h3 with h | ⟨γ, hγ, h⟩
    · exact (min_le_left _ _).trans h
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ hK]
      linarith [hd γ hγ]
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun γ _ => norm_nonneg (res γ)).trans hR
  -- zeros in the rectangle are listed
  have hZ : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T →
      (∀ γ ∈ Q, s ≠ rho γ) → riemannZeta s ≠ 0 := by
    intro s h1 h2 h3 hne h0
    rcases hstrip s h1 h2 h3 with h | ⟨γ, hγ, h⟩
    · rw [h0, norm_zero] at h; linarith
    · rw [h0, norm_zero, mul_zero] at h
      exact hne γ hγ (sub_eq_zero.mp (norm_le_zero_iff.mp h))
  have hQ0 : ∀ γ ∈ Q, γ ≠ 0 ∧ |γ| < T := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := hQm γ hγ
    refine ⟨fun h => ?_, by linarith⟩
    rw [h, abs_zero] at h1; norm_num at h1
  -- the left edge
  have hBl : ∀ y ∈ Icc 0 T, ‖Phi Q (((1 / 2 - δ' : ℝ) : ℂ) + y * I)‖ ≤ (4 * K + R) / δ' := by
    intro y hy
    set s : ℂ := ((1 / 2 - δ' : ℝ) : ℂ) + y * I with hs
    have hre : s.re = 1 / 2 - δ' := by simp [hs]
    have him : s.im = y := by simp [hs]
    have hd : ∀ γ ∈ Q, δ' ≤ ‖s - rho γ‖ := fun γ _ => by
      have := re_le_norm_sub_rho s γ
      rw [hre, show 1 / 2 - δ' - 1 / 2 = -δ' by ring, abs_neg, abs_of_pos hδ] at this
      exact this
    have hz := hlow s (by rw [hre]) (by rw [hre]; linarith) (by rw [him, abs_le]; constructor <;>
      linarith [hy.1, hy.2]) δ' hd
    rw [min_eq_right hmK'] at hz
    have hn : 1 / 4 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos (by linarith)] at this; linarith
    have := norm_Phi_le (by positivity) hδ hn hz hd hR
    have e : 4 / (δ' / K) + R / δ' = (4 * K + R) / δ' := by field_simp
    rwa [e] at this
  -- the horizontal edges
  have hedge : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T →
      (∀ γ ∈ Q, 1 / 2 ≤ |s.im - γ|) → ‖Phi Q s‖ ≤ 4 / m0 + 2 * R := by
    intro s h1 h2 h3 hγ
    have hd : ∀ γ ∈ Q, 1 / 2 ≤ ‖s - rho γ‖ := fun γ hq =>
      (hγ γ hq).trans (im_le_norm_sub_rho s γ)
    have hz := hlow s h1 h2 h3 (1 / 2) hd
    rw [min_eq_left (by rw [div_div]; exact hm2)] at hz
    have hn : 1 / 4 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [abs_of_pos (by linarith)] at this; linarith
    have := norm_Phi_le hm0 (by norm_num) hn hz hd hR
    rwa [div_div_eq_mul_div, div_one, mul_comm R 2] at this
  have hBe : ∀ x ∈ Icc (1 / 2 - δ') (1 / 2 + a),
      ‖Phi Q (x : ℂ)‖ ≤ 4 / m0 + 2 * R ∧ ‖Phi Q (x + T * I)‖ ≤ 4 / m0 + 2 * R := by
    intro x hx
    constructor
    · refine hedge _ (by simpa using hx.1) (by simpa using hx.2) (by simp; linarith) ?_
      intro γ hγ
      simp only [ofReal_im, zero_sub, abs_neg]
      exact (hQm γ hγ).1
    · refine hedge _ (by simpa using hx.1) (by simpa using hx.2) (by simp [abs_of_pos hT]) ?_
      intro γ hγ
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      have := (hQm γ hγ).2
      have := le_abs_self γ
      rw [abs_of_nonneg (by linarith)]
      linarith
  -- the regular part and the spectral mean
  have hreg := regular_part_le hT ha hδ haδ ha4 hδ4 hY.le hsymm hQ0 hzero hsimple hZ hBl hBe
  have hline : ∀ t ∈ Icc (-T) T, riemannZeta (1 / 2 + (a - I * t)) ≠ 0 := by
    intro t ht
    refine hZ _ (by simp; linarith) (by simp) (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      fun γ _ h => ?_
    have := congrArg Complex.re h
    simp [rho] at this
    linarith
  have hspec := spectral_lower hT ha ha4 hY hline hR hreg
  -- the local bound for the stopped criterion
  have hlocal : ∀ t ∈ Icc (-T) T,
      let s : ℂ := 1 / 2 + (a - I * t)
      s * zeta1 s ≠ 0 ∧ ‖(s + 1) ^ 3 / (s * zeta1 s)‖ ≤ 8 * (T + 2) ^ 3 * K / a := by
    intro t ht
    simp only
    set s : ℂ := 1 / 2 + (a - I * t) with hs
    have hre : s.re = 1 / 2 + a := by simp [hs]
    have him : s.im = -t := by simp [hs]
    have hd : ∀ γ ∈ Q, a ≤ ‖s - rho γ‖ := fun γ _ => by
      have := re_le_norm_sub_rho s γ
      rw [hre, show 1 / 2 + a - 1 / 2 = a by ring, abs_of_pos ha] at this
      exact this
    have hz := hlow s (by rw [hre]; linarith) (by rw [hre]) (by
      rw [him, abs_neg, abs_le]; exact ⟨ht.1, ht.2⟩) a hd
    rw [min_eq_right hmK] at hz
    have hne1 : s ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
    rw [zeta1_of_ne hne1]
    have hs0 : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos (by linarith)] at this; linarith
    have hs1 : 1 / 4 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [sub_re, hre, one_re, abs_of_neg (by linarith)] at this; linarith
    have hs2 : ‖s + 1‖ ≤ T + 2 := by
      have := Complex.norm_le_abs_re_add_abs_im (s + 1)
      rw [add_re, hre, one_re, add_im, him, one_im, add_zero, abs_neg,
        abs_of_pos (by linarith)] at this
      have : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      linarith
    have haK : 0 < a / K := by positivity
    have hden : a / (8 * K) ≤ ‖s * ((s - 1) * riemannZeta s)‖ := by
      rw [norm_mul, norm_mul]
      have e : a / (8 * K) = 1 / 2 * (1 / 4 * (a / K)) := by field_simp; ring
      rw [e]
      exact mul_le_mul hs0 (mul_le_mul hs1 hz haK.le (by linarith)) (by positivity)
        (by linarith)
    have hpos : 0 < ‖s * ((s - 1) * riemannZeta s)‖ := lt_of_lt_of_le (by positivity) hden
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    rw [norm_div, norm_pow, div_le_iff₀ hpos]
    have hp : ‖s + 1‖ ^ 3 ≤ (T + 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hs2 3
    have e : 8 * (T + 2) ^ 3 * K / a * (a / (8 * K)) = (T + 2) ^ 3 := by field_simp
    have hL0 : 0 ≤ 8 * (T + 2) ^ 3 * K / a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden hL0]
  exact mertens_counterexample_of_stopped_fejer_certificate hT hU ha (by linarith) hlocal
    (lt_of_lt_of_le hmain hspec)

end MertensDisproof.MertensLocatedBound
