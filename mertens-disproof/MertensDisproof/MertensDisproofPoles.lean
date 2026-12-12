module

public import Mathlib

@[expose] public section

/-!
# Poles of `1 / (s ζ(s))` on the critical line

* `mellin_identity_extend`: an identity `F s = c / (s - 1/2) - σ / (s ζ s)` known for `Re s > 1`,
  with `F` holomorphic on `Re s > 1/2`, extends to `Re s > 1/2` and forces `ζ s ≠ 0` there.
* `Phi_bounded`, `Phi_tendsto`: after subtracting the principal parts at a complete list of simple
  zeros on the critical segment, `1 / (s ζ s)` stays bounded up to the segment.
-/

namespace MertensDisproof

open Complex Filter Topology Set

/-- `(s - 1) ζ(s)`, with the removable singularity at `1` filled in. -/
noncomputable def zeta1 : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zeta1_of_ne {s : ℂ} (hs : s ≠ 1) : zeta1 s = (s - 1) * riemannZeta s := by
  simp [zeta1, Function.update_of_ne hs]

theorem zeta1_differentiable : Differentiable ℂ zeta1 := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact zeta1_of_ne ht
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) t :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta ht)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact zeta1_of_ne hu
    · simpa only [zeta1, continuousAt_update_same] using riemannZeta_residue_one

/-- Analytic continuation of the Mellin identity from `Re s > 1` to `Re s > 1/2`. -/
theorem mellin_identity_extend {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re})
    {c σ : ℂ} (hσ : σ ≠ 0)
    (hid : ∀ s : ℂ, 1 < s.re → F s = c / (s - 1 / 2) - σ / (s * riemannZeta s))
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 ∧ F s = c / (s - 1 / 2) - σ / (s * riemannZeta s) := by
  set Ω : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hne : ∀ z ∈ Ω, z - 1 / 2 ≠ 0 := by
    intro z hz h
    have : z.re = 1 / 2 := by
      have := congrArg Complex.re (sub_eq_zero.mp h); simpa using this
    simp only [hΩ, mem_ofPred_eq] at hz
    linarith
  have hne0 : ∀ z ∈ Ω, z ≠ 0 := by
    intro z hz h
    simp only [hΩ, mem_ofPred_eq, h, Complex.zero_re] at hz
    linarith
  -- the two holomorphic functions on `Ω`
  set L : ℂ → ℂ := fun z => z * zeta1 z * (c - (z - 1 / 2) * F z) with hL
  set R : ℂ → ℂ := fun z => σ * (z - 1) * (z - 1 / 2) with hR
  have hLd : DifferentiableOn ℂ L Ω := by
    refine ((differentiableOn_id.mul zeta1_differentiable.differentiableOn).mul ?_)
    exact (differentiableOn_const c).sub (((differentiableOn_id.sub_const (1 / 2))).mul hFd)
  have hRd : DifferentiableOn ℂ R Ω := by
    simp only [hR]; fun_prop
  have h2 : (2 : ℂ) ∈ Ω := by simp [hΩ]; norm_num
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hzΩ : z ∈ Ω := by simp only [hΩ, mem_ofPred_eq]; linarith
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz'
    have hz0 := hne0 z hzΩ
    have hzh := hne z hzΩ
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have e1 : (z - 1 / 2) * (c / (z - 1 / 2)) = c := mul_div_cancel₀ _ hzh
    have e2 : z * riemannZeta z * (σ / (z * riemannZeta z)) = σ :=
      mul_div_cancel₀ _ (mul_ne_zero hz0 hζ)
    simp only [hL, hR, zeta1_of_ne hz1, hid z hz']
    linear_combination (-(z * (z - 1) * riemannZeta z)) * e1 + (z - 1) * (z - 1 / 2) * e2
  have heq := (hLd.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hΩo) hΩc h2 hev
  have hs' : s ∈ Ω := hs
  have h := heq hs'
  simp only [hL, hR, zeta1_of_ne hs1] at h
  have hs0 := hne0 s hs'
  have hsh := hne s hs'
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  -- cancel `s - 1`
  have h' : s * riemannZeta s * (c - (s - 1 / 2) * F s) = σ * (s - 1 / 2) := by
    have : (s - 1) * (s * riemannZeta s * (c - (s - 1 / 2) * F s)) = (s - 1) * (σ * (s - 1 / 2)) := by
      linear_combination h
    exact mul_left_cancel₀ hs1' this
  have hζ : riemannZeta s ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at h'
    exact (mul_ne_zero hσ hsh) h'.symm
  refine ⟨hζ, ?_⟩
  have e1 : (s - 1 / 2) * (c / (s - 1 / 2)) = c := mul_div_cancel₀ _ hsh
  have e2 : s * riemannZeta s * (σ / (s * riemannZeta s)) = σ :=
    mul_div_cancel₀ _ (mul_ne_zero hs0 hζ)
  have key : (s * riemannZeta s * (s - 1 / 2)) *
      (F s - (c / (s - 1 / 2) - σ / (s * riemannZeta s))) = 0 := by
    linear_combination -h' - s * riemannZeta s * e1 + (s - 1 / 2) * e2
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 (mul_ne_zero (mul_ne_zero hs0 hζ) hsh)
  · exact sub_eq_zero.mp h0

/-- Subtracting the principal part at a simple zero leaves a locally bounded function. -/
theorem bdd_near_simple_zero {g : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p) (h0 : g p = 0)
    (h1 : deriv g p ≠ 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] p, ‖1 / g s - 1 / (deriv g p * (s - p))‖ ≤ C := by
  obtain ⟨U, hUp, hUo, hUd⟩ : ∃ U : Set ℂ, p ∈ U ∧ IsOpen U ∧ DifferentiableOn ℂ g U := by
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp hg.eventually_analyticAt
    exact ⟨U, hpU, hUo, fun z hz => (hU z hz).differentiableAt.differentiableWithinAt⟩
  have hUn : U ∈ 𝓝 p := hUo.mem_nhds hUp
  set q : ℂ → ℂ := dslope g p with hq
  have hqd : DifferentiableOn ℂ q U := (differentiableOn_dslope hUn).mpr hUd
  have hqdp : DifferentiableAt ℂ q p := hqd.differentiableAt hUn
  have hqp : q p = deriv g p := dslope_same g p
  have hqp0 : q p ≠ 0 := hqp ▸ h1
  have hcont : ContinuousAt (dslope q p) p := continuousAt_dslope_same.mpr hqdp
  have hqc : ContinuousAt q p := hqdp.continuousAt
  have hpos : 0 < ‖q p‖ := norm_pos_iff.mpr hqp0
  have ev1 : ∀ᶠ s in 𝓝 p, ‖dslope q p s‖ ≤ ‖dslope q p p‖ + 1 := by
    have := hcont.norm.eventually (ge_mem_nhds (lt_add_one ‖dslope q p p‖))
    exact this
  have ev2 : ∀ᶠ s in 𝓝 p, ‖q p‖ / 2 ≤ ‖q s‖ := by
    have := hqc.norm.eventually (le_mem_nhds (half_lt_self hpos))
    exact this
  refine ⟨(‖dslope q p p‖ + 1) / (‖q p‖ / 2 * ‖q p‖), ?_⟩
  have ev1' := nhdsWithin_le_nhds (s := ({p}ᶜ : Set ℂ)) ev1
  have ev2' := nhdsWithin_le_nhds (s := ({p}ᶜ : Set ℂ)) ev2
  filter_upwards [ev1', ev2', self_mem_nhdsWithin] with s hs1 hs2 hsp
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hqs0 : q s ≠ 0 := by
    intro h; rw [h, norm_zero] at hs2; linarith [half_pos hpos]
  have hgs : g s = (s - p) * q s := by
    have := sub_smul_dslope g p s
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hqs : q s - q p = (s - p) * dslope q p s := by
    have := sub_smul_dslope q p s
    rw [smul_eq_mul] at this
    exact this.symm
  have hform : 1 / g s - 1 / (deriv g p * (s - p)) = -(dslope q p s) / (q s * q p) := by
    rw [hgs, ← hqp]
    field_simp
    linear_combination -hqs
  rw [hform, norm_div, norm_neg, norm_mul]
  have hden : 0 < ‖q p‖ / 2 * ‖q p‖ := mul_pos (half_pos hpos) hpos
  calc ‖dslope q p s‖ / (‖q s‖ * ‖q p‖) ≤ (‖dslope q p p‖ + 1) / (‖q s‖ * ‖q p‖) := by
        exact div_le_div_of_nonneg_right hs1 (by positivity)
    _ ≤ (‖dslope q p p‖ + 1) / (‖q p‖ / 2 * ‖q p‖) := by
        refine div_le_div_of_nonneg_left (by positivity) hden ?_
        exact mul_le_mul_of_nonneg_right hs2 hpos.le

/-! ### The zero set on a critical segment -/

/-- The point `1/2 + iγ` of the critical line. -/
noncomputable def rho (γ : ℝ) : ℂ := 1 / 2 + I * γ

/-- The residue of `1 / (s ζ(s))` at a simple zero `1/2 + iγ`. -/
noncomputable def res (γ : ℝ) : ℂ := 1 / (rho γ * deriv riemannZeta (rho γ))

/-- Sum of the principal parts. -/
noncomputable def polePart (Q : Finset ℝ) (s : ℂ) : ℂ := ∑ γ ∈ Q, res γ / (s - rho γ)

/-- `1 / (s ζ(s))` minus its principal parts on the critical segment. -/
noncomputable def Phi (Q : Finset ℝ) (s : ℂ) : ℂ := 1 / (s * riemannZeta s) - polePart Q s

/-- `Q` is exactly the set of ordinates in `[-T, T]` of zeros on the critical line, all simple. -/
structure ZeroSet (T : ℝ) (Q : Finset ℝ) : Prop where
  lt : ∀ γ ∈ Q, |γ| < T
  zero : ∀ γ ∈ Q, riemannZeta (rho γ) = 0
  simple : ∀ γ ∈ Q, deriv riemannZeta (rho γ) ≠ 0
  complete : ∀ t : ℝ, |t| ≤ T → riemannZeta (rho t) = 0 → t ∈ Q

theorem rho_re (γ : ℝ) : (rho γ).re = 1 / 2 := by simp [rho]

theorem rho_im (γ : ℝ) : (rho γ).im = γ := by simp [rho]

theorem rho_ne_zero (γ : ℝ) : rho γ ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [rho_re] at this; simp at this

theorem rho_ne_one (γ : ℝ) : rho γ ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [rho_re] at this; norm_num at this

theorem rho_injective : Function.Injective rho := by
  intro a b h; have := congrArg Complex.im h; rwa [rho_im, rho_im] at this

theorem eq_rho_of_re {p : ℂ} (h : p.re = 1 / 2) : p = rho p.im := by
  apply Complex.ext
  · rw [rho_re, h]
  · rw [rho_im]

theorem continuousAt_sum_div (Q : Finset ℝ) (a b : ℝ → ℂ) {p : ℂ} (h : ∀ γ ∈ Q, p ≠ b γ) :
    ContinuousAt (fun s : ℂ => ∑ γ ∈ Q, a γ / (s - b γ)) p := by
  have h1 : ∀ γ ∈ Q, Tendsto (fun s : ℂ => a γ / (s - b γ)) (𝓝 p) (𝓝 (a γ / (p - b γ))) := by
    intro γ hγ
    have hsub : Tendsto (fun s : ℂ => s - b γ) (𝓝 p) (𝓝 (p - b γ)) :=
      tendsto_id.sub tendsto_const_nhds
    have hinv : Tendsto (fun s : ℂ => (s - b γ)⁻¹) (𝓝 p) (𝓝 (p - b γ)⁻¹) :=
      hsub.inv₀ (sub_ne_zero.mpr (h γ hγ))
    have hmul : Tendsto (fun s : ℂ => a γ * (s - b γ)⁻¹) (𝓝 p) (𝓝 (a γ * (p - b γ)⁻¹)) :=
      hinv.const_mul (a γ)
    simpa only [div_eq_mul_inv] using hmul
  exact tendsto_finsetSum Q h1

theorem continuousAt_polePart {Q : Finset ℝ} {p : ℂ} (h : ∀ γ ∈ Q, p ≠ rho γ) :
    ContinuousAt (fun s : ℂ => ∑ γ ∈ Q, res γ / (s - rho γ)) p :=
  continuousAt_sum_div Q res rho h

theorem continuousAt_one_div_mul_zeta {p : ℂ} (hp1 : p ≠ 1) (hp0 : p ≠ 0)
    (hζ0 : riemannZeta p ≠ 0) : ContinuousAt (fun s : ℂ => 1 / (s * riemannZeta s)) p := by
  have h1 : ContinuousAt (fun s : ℂ => s * riemannZeta s) p :=
    continuousAt_id.mul (differentiableAt_riemannZeta hp1).continuousAt
  have h2 : ContinuousAt (fun s : ℂ => (s * riemannZeta s)⁻¹) p :=
    h1.inv₀ (mul_ne_zero hp0 hζ0)
  simpa only [one_div] using h2

theorem Phi_continuousAt {Q : Finset ℝ} {p : ℂ} (hp1 : p ≠ 1) (hp0 : p ≠ 0)
    (hζ0 : riemannZeta p ≠ 0) (h : ∀ γ ∈ Q, p ≠ rho γ) : ContinuousAt (Phi Q) p :=
  (continuousAt_one_div_mul_zeta hp1 hp0 hζ0).sub (continuousAt_polePart h)

/-- Local boundedness of `Phi` (off the poles) near every point of the closed half-strip. -/
theorem Phi_locally_bounded {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {p : ℂ} (hp1 : 1 / 2 ≤ p.re) (hp2 : p.re ≤ 3 / 4) (hp3 : |p.im| ≤ T) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 p, 1 / 2 < s.re → ‖Phi Q s‖ ≤ C := by
  classical
  have hp_ne1 : p ≠ 1 := by
    intro h; rw [h] at hp2; norm_num at hp2
  have hp_ne0 : p ≠ 0 := by
    intro h; rw [h] at hp1; norm_num at hp1
  have hζd : DifferentiableAt ℂ riemannZeta p := differentiableAt_riemannZeta hp_ne1
  by_cases hpQ : ∃ γ0 ∈ Q, p = rho γ0
  · -- a pole
    obtain ⟨γ0, hγ0, rfl⟩ := hpQ
    set g : ℂ → ℂ := fun s => s * riemannZeta s with hg
    have hga : AnalyticAt ℂ g (rho γ0) := by
      have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      have hd : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) := fun z hz =>
        (differentiableAt_id.mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
      exact (hd.analyticOnNhd hopen) _ hp_ne1
    have hg0 : g (rho γ0) = 0 := by simp [hg, hQ.zero γ0 hγ0]
    have hgd : deriv g (rho γ0) = rho γ0 * deriv riemannZeta (rho γ0) := by
      have h : HasDerivAt g (1 * riemannZeta (rho γ0) + rho γ0 * deriv riemannZeta (rho γ0))
          (rho γ0) := (hasDerivAt_id' (rho γ0)).mul hζd.hasDerivAt
      rw [h.deriv, hQ.zero γ0 hγ0]
      ring
    have hgd0 : deriv g (rho γ0) ≠ 0 := by
      rw [hgd]; exact mul_ne_zero (rho_ne_zero γ0) (hQ.simple γ0 hγ0)
    obtain ⟨C1, hC1⟩ := bdd_near_simple_zero hga hg0 hgd0
    -- the other principal parts are continuous at `rho γ0`
    set others : ℂ → ℂ := fun s => ∑ γ ∈ Q.erase γ0, res γ / (s - rho γ) with hothers
    have hoc : ContinuousAt others (rho γ0) :=
      continuousAt_polePart fun γ hγ h => (Finset.ne_of_mem_erase hγ) (rho_injective h).symm
    have ev2 : ∀ᶠ s in 𝓝 (rho γ0), ‖others s‖ ≤ ‖others (rho γ0)‖ + 1 :=
      hoc.norm.eventually (ge_mem_nhds (lt_add_one _))
    refine ⟨C1 + (‖others (rho γ0)‖ + 1), ?_⟩
    have hC1' := eventually_nhdsWithin_iff.mp hC1
    filter_upwards [hC1', ev2] with s hs1 hs2 hsre
    have hsne : s ≠ rho γ0 := by
      intro h; rw [h, rho_re] at hsre; exact lt_irrefl _ hsre
    have hs1' := hs1 hsne
    have hsplit : Phi Q s = (1 / g s - 1 / (deriv g (rho γ0) * (s - rho γ0))) - others s := by
      simp only [Phi, polePart, hothers, hg]
      rw [← Finset.add_sum_erase Q _ hγ0, hgd, res]
      have h1 : s - rho γ0 ≠ 0 := sub_ne_zero.mpr hsne
      have h2 := rho_ne_zero γ0
      have h3 := hQ.simple γ0 hγ0
      field_simp
      ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hs1' hs2)
  · -- a regular point
    rw [not_exists] at hpQ
    have hζ0 : riemannZeta p ≠ 0 := by
      rcases hp1.lt_or_eq with h | h
      · exact hRH p h hp_ne1
      · intro h0
        have hpe := eq_rho_of_re h.symm
        rw [hpe] at h0
        exact hpQ p.im ⟨hQ.complete p.im hp3 h0, hpe⟩
    have hc : ContinuousAt (Phi Q) p :=
      Phi_continuousAt hp_ne1 hp_ne0 hζ0 fun γ hγ h => hpQ γ ⟨hγ, h⟩
    refine ⟨‖Phi Q p‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (ge_mem_nhds (lt_add_one _))] with s hs _
    exact hs

/-- `Phi` is bounded on the half-strip `1/2 < Re s ≤ 3/4`, `|Im s| ≤ T`. -/
theorem Phi_bounded {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 4 → |s.im| ≤ T → ‖Phi Q s‖ ≤ C := by
  classical
  set R : Set ℂ := Icc (1 / 2 : ℝ) (3 / 4) ×ℂ Icc (-T) T with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ p : ℂ, p ∈ R ↔ (1 / 2 ≤ p.re ∧ p.re ≤ 3 / 4) ∧ (-T ≤ p.im ∧ p.im ≤ T) := by
    intro p; simp [hR, Complex.mem_reProdIm]
  have hloc : ∀ p ∈ R, ∃ C : ℝ, ∀ᶠ s in 𝓝 p, 1 / 2 < s.re → ‖Phi Q s‖ ≤ C := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hmem p).mp hp
    exact Phi_locally_bounded hQ hRH h1 h2 (abs_le.mpr ⟨h3, h4⟩)
  choose! C hC using hloc
  obtain ⟨t, htR, hcover⟩ := hRc.elim_nhds_subcover
    (fun p => {s : ℂ | 1 / 2 < s.re → ‖Phi Q s‖ ≤ C p}) (fun p hp => hC p hp)
  refine ⟨∑ p ∈ t, |C p|, fun s hs1 hs2 hs3 => ?_⟩
  have hsR : s ∈ R := (hmem s).mpr ⟨⟨hs1.le, hs2⟩, abs_le.mp hs3⟩
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp (hcover hsR)
  have h1 : ‖Phi Q s‖ ≤ C p := hsp hs1
  have h2 : |C p| ≤ ∑ p ∈ t, |C p| :=
    Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) hp
  exact h1.trans ((le_abs_self _).trans h2)

/-- Boundary values of `Phi` away from the poles. -/
theorem Phi_tendsto {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q) {t : ℝ} (ht : |t| ≤ T)
    (htQ : -t ∉ Q) :
    Tendsto (fun ε : ℝ => Phi Q (1 / 2 + ε - I * t)) (𝓝[>] 0) (𝓝 (Phi Q (1 / 2 - I * t))) := by
  set p : ℂ := 1 / 2 - I * t with hp
  have hpr : p = rho (-t) := by simp [hp, rho]; ring
  have hp_ne1 : p ≠ 1 := hpr ▸ rho_ne_one _
  have hp_ne0 : p ≠ 0 := hpr ▸ rho_ne_zero _
  have hζd : DifferentiableAt ℂ riemannZeta p := differentiableAt_riemannZeta hp_ne1
  have hζ0 : riemannZeta p ≠ 0 := by
    intro h0
    rw [hpr] at h0
    exact htQ (hQ.complete (-t) (by rwa [abs_neg]) h0)
  have hc : ContinuousAt (Phi Q) p :=
    Phi_continuousAt hp_ne1 hp_ne0 hζ0 fun γ hγ h =>
      htQ ((rho_injective (hpr.symm.trans h)) ▸ hγ)
  have hlin : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) + ε - I * t) (𝓝[>] 0) (𝓝 p) := by
    have : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) + ε - I * t) (𝓝 0) (𝓝 ((1 / 2 : ℂ) + (0 : ℝ) - I * t)) := by
      refine Tendsto.sub (Tendsto.add tendsto_const_nhds ?_) tendsto_const_nhds
      exact (Complex.continuous_ofReal.tendsto 0)
    have h0 : (1 / 2 : ℂ) + (0 : ℝ) - I * t = p := by simp [hp]
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact hc.tendsto.comp hlin

end MertensDisproof
