module

public import MertensDisproof.MertensLocatedBoundStopped
public import MertensDisproof.MertensDisproofGlue

@[expose] public section

/-!
# The regular part of the spectral mean, by a contour shift across the critical line

On the line `Re s = 1/2 + a` the Fejér-weighted spectral mean of `Phi Q s = 1/(s ζ(s)) - (poles)`
is small when the frequency `Y` is large.  We do not integrate by parts (the derivative of `Phi`
near a zero is only bounded after a cancellation analysis); instead we move the contour to the
left across the critical line, to `Re s = 1/2 - δ'`, where `e^{-itY} = e^{(s - 1/2 - a) Y}` is
smaller than `e^{-(a + δ') Y}`.  The singularities of `Phi` at the listed simple zeros are
removable, and the only zero information used is that `ζ` has no other zero in the thin
rectangle `1/2 - δ' ≤ Re s ≤ 1/2 + a`, `|Im s| ≤ T`.

The kernel `tri T` is a polynomial on `[-T, 0]` and on `[0, T]`; we shift the half with
`Im s ∈ [0, T]` and get the other half by conjugation symmetry of `Phi`.
-/

namespace MertensDisproof.MertensLocatedBound

open Complex MeasureTheory Set Filter Topology MertensDisproof
open scoped Interval

/-! ### Removable singularities -/

open Classical in
/-- `Phi` with its removable singularities at the listed zeros filled in. -/
noncomputable def PhiR (Q : Finset ℝ) (s : ℂ) : ℂ :=
  if ∃ γ ∈ Q, s = rho γ then limUnder (𝓝[≠] s) (Phi Q) else Phi Q s

theorem PhiR_of_not {Q : Finset ℝ} {s : ℂ} (h : ∀ γ ∈ Q, s ≠ rho γ) : PhiR Q s = Phi Q s := by
  unfold PhiR
  rw [if_neg (show ¬∃ γ ∈ Q, s = rho γ from ?_)]
  rintro ⟨γ, hγ, hs⟩
  exact h γ hγ hs

/-- `Phi` is differentiable away from the poles and the zeros of `s ζ(s)`. -/
theorem Phi_differentiableAt {Q : Finset ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) (hQ : ∀ γ ∈ Q, s ≠ rho γ) : DifferentiableAt ℂ (Phi Q) s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => z * riemannZeta z) s :=
    differentiableAt_id.mul (differentiableAt_riemannZeta h1)
  have h1' : DifferentiableAt ℂ (fun z : ℂ => 1 / (z * riemannZeta z)) s :=
    (differentiableAt_const (1 : ℂ)).fun_div hd (mul_ne_zero h0 hζ)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ∑ γ ∈ Q, res γ / (z - rho γ)) s :=
    DifferentiableAt.fun_sum fun γ hγ => (differentiableAt_const (res γ)).fun_div
      (differentiableAt_id.sub_const (rho γ)) (sub_ne_zero.mpr (hQ γ hγ))
  have e : Phi Q = fun z : ℂ => 1 / (z * riemannZeta z) - ∑ γ ∈ Q, res γ / (z - rho γ) := by
    funext z; rfl
  rw [e]
  exact h1'.sub h2

/-- The finitely many poles stay away from any point that is not one of them. -/
theorem eventually_ne_poles (Q : Finset ℝ) {p : ℂ} (S : Finset ℝ)
    (h : ∀ γ ∈ S, p ≠ rho γ) : ∀ᶠ s in 𝓝 p, ∀ γ ∈ S, s ≠ rho γ := by
  rw [Filter.eventually_all_finset]
  intro γ hγ
  exact (isOpen_compl_singleton.mem_nhds (h γ hγ))

/-- Near a listed simple zero, `Phi` is bounded on a punctured neighbourhood. -/
theorem Phi_bdd_near {Q : Finset ℝ} {γ0 : ℝ} (hγ0 : γ0 ∈ Q)
    (hz : riemannZeta (rho γ0) = 0) (hs : deriv riemannZeta (rho γ0) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (rho γ0), ‖Phi Q s‖ ≤ C := by
  classical
  have hp_ne1 : rho γ0 ≠ 1 := rho_ne_one γ0
  have hζd : DifferentiableAt ℂ riemannZeta (rho γ0) := differentiableAt_riemannZeta hp_ne1
  set g : ℂ → ℂ := fun s => s * riemannZeta s with hg
  have hga : AnalyticAt ℂ g (rho γ0) := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) := fun z hz =>
      (differentiableAt_id.mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
    exact (hd.analyticOnNhd hopen) _ hp_ne1
  have hg0 : g (rho γ0) = 0 := by simp [hg, hz]
  have hgd : deriv g (rho γ0) = rho γ0 * deriv riemannZeta (rho γ0) := by
    have h : HasDerivAt g (1 * riemannZeta (rho γ0) + rho γ0 * deriv riemannZeta (rho γ0))
        (rho γ0) := (hasDerivAt_id' (rho γ0)).mul hζd.hasDerivAt
    rw [h.deriv, hz]
    ring
  have hgd0 : deriv g (rho γ0) ≠ 0 := by
    rw [hgd]; exact mul_ne_zero (rho_ne_zero γ0) hs
  obtain ⟨C1, hC1⟩ := bdd_near_simple_zero hga hg0 hgd0
  set others : ℂ → ℂ := fun s => ∑ γ ∈ Q.erase γ0, res γ / (s - rho γ) with hothers
  have hoc : ContinuousAt others (rho γ0) :=
    continuousAt_polePart fun γ hγ h => (Finset.ne_of_mem_erase hγ) (rho_injective h).symm
  have ev2 : ∀ᶠ s in 𝓝 (rho γ0), ‖others s‖ ≤ ‖others (rho γ0)‖ + 1 :=
    hoc.norm.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨C1 + (‖others (rho γ0)‖ + 1), ?_⟩
  filter_upwards [hC1, nhdsWithin_le_nhds ev2, self_mem_nhdsWithin] with s hs1 hs2 hsne
  have hsne' : s ≠ rho γ0 := hsne
  have hsplit : Phi Q s = (1 / g s - 1 / (deriv g (rho γ0) * (s - rho γ0))) - others s := by
    simp only [Phi, polePart, hothers, hg]
    rw [← Finset.add_sum_erase Q _ hγ0, hgd, res]
    have h1 : s - rho γ0 ≠ 0 := sub_ne_zero.mpr hsne'
    have h2 := rho_ne_zero γ0
    field_simp
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add hs1 hs2)

/-- The filled-in function is differentiable at a listed simple zero. -/
theorem PhiR_differentiableAt_pole {Q : Finset ℝ} {γ0 : ℝ} (hγ0 : γ0 ∈ Q)
    (hz : riemannZeta (rho γ0) = 0) (hs : deriv riemannZeta (rho γ0) ≠ 0) :
    DifferentiableAt ℂ (PhiR Q) (rho γ0) := by
  classical
  set p := rho γ0 with hp
  obtain ⟨C, hC⟩ := Phi_bdd_near hγ0 hz hs
  have hne : ∀ᶠ s in 𝓝[≠] p, riemannZeta s ≠ 0 :=
    (differentiableAt_riemannZeta (rho_ne_one γ0)).hasDerivAt.eventually_ne (c := 0) hs
  have hothers : ∀ᶠ s in 𝓝 p, ∀ γ ∈ Q.erase γ0, s ≠ rho γ :=
    eventually_ne_poles Q _ fun γ hγ h => (Finset.ne_of_mem_erase hγ) (rho_injective h).symm
  have h0 : ∀ᶠ s in 𝓝 p, s ≠ 0 := isOpen_compl_singleton.mem_nhds (rho_ne_zero γ0)
  have h1 : ∀ᶠ s in 𝓝 p, s ≠ 1 := isOpen_compl_singleton.mem_nhds (rho_ne_one γ0)
  have hgood : ∀ᶠ s in 𝓝[≠] p, DifferentiableAt ℂ (Phi Q) s ∧ ‖Phi Q s‖ ≤ C := by
    filter_upwards [hC, hne, nhdsWithin_le_nhds hothers, nhdsWithin_le_nhds h0,
      nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hsC hsz hso hs0 hs1 hsp
    refine ⟨Phi_differentiableAt hs0 hs1 hsz fun γ hγ => ?_, hsC⟩
    by_cases hg : γ = γ0
    · subst hg; exact hsp
    · exact hso γ (Finset.mem_erase.mpr ⟨hg, hγ⟩)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hgood)
  have hdiff : DifferentiableOn ℂ (Function.update (Phi Q) p (limUnder (𝓝[≠] p) (Phi Q)))
      (Metric.ball p r) := by
    refine differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds p hr) ?_ ?_
    · intro s hs
      exact ((hball s hs.1 hs.2).1).differentiableWithinAt
    · refine ⟨C, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact (hball s hs.1 hs.2).2
  have hdp := hdiff.differentiableAt (Metric.ball_mem_nhds p hr)
  refine hdp.congr_of_eventuallyEq ?_
  filter_upwards [hothers] with s hs
  by_cases hsp : s = p
  · subst hsp
    unfold PhiR
    rw [if_pos ⟨γ0, hγ0, rfl⟩, Function.update_self]
  · rw [Function.update_of_ne hsp, PhiR_of_not]
    intro γ hγ
    by_cases hg : γ = γ0
    · subst hg; exact hsp
    · exact hs γ (Finset.mem_erase.mpr ⟨hg, hγ⟩)

/-- Away from the listed poles, the filled-in function is `Phi` near the point. -/
theorem PhiR_differentiableAt_regular {Q : Finset ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) (hQ : ∀ γ ∈ Q, s ≠ rho γ) : DifferentiableAt ℂ (PhiR Q) s := by
  refine (Phi_differentiableAt h0 h1 hζ hQ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_poles Q Q hQ] with z hz
  exact PhiR_of_not hz

/-! ### Conjugation symmetry -/

theorem Phi_conj {Q : Finset ℝ} (hsymm : ∀ γ ∈ Q, -γ ∈ Q) (s : ℂ) :
    Phi Q ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Phi Q s) := by
  unfold Phi polePart
  rw [map_sub, map_div₀, map_one, map_mul, riemannZeta_conj, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) (fun γ hγ => hsymm γ hγ)
    (fun γ hγ => hsymm γ hγ) (fun γ _ => neg_neg γ) (fun γ _ => neg_neg γ) ?_
  intro γ _
  rw [map_div₀, map_sub, res_neg, Complex.conj_conj, ← rho_neg, neg_neg]

/-! ### The rectangle -/

/-- The boundary identity of a holomorphic function on a rectangle, as a bound for the right
edge. -/
theorem right_edge_le {f : ℂ → ℂ} {x1 x2 y1 y2 : ℝ}
    (hf : DifferentiableOn ℂ f ([[x1, x2]] ×ℂ [[y1, y2]])) :
    ‖∫ y in y1..y2, f (x2 + y * I)‖ ≤ ‖∫ y in y1..y2, f (x1 + y * I)‖ +
      ‖∫ x in x1..x2, f (x + y1 * I)‖ + ‖∫ x in x1..x2, f (x + y2 * I)‖ := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (x1 + y1 * I) (x2 + y2 * I)
    (by simpa using hf)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  have e : I * ∫ y in y1..y2, f (x2 + y * I) =
      I * (∫ y in y1..y2, f (x1 + y * I)) - (∫ x in x1..x2, f (x + y1 * I)) +
        (∫ x in x1..x2, f (x + y2 * I)) := by
    linear_combination h
  have hn : ‖∫ y in y1..y2, f (x2 + y * I)‖ = ‖I * ∫ y in y1..y2, f (x2 + y * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [hn, e]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
  rw [norm_mul, Complex.norm_I, one_mul]

/-- The kernel half `1 + I(s - c)/T` (equal to `1 + t/T` at `s = c - i t`). -/
theorem norm_kernel_le {T c : ℝ} (hT : 0 < T) {s : ℂ} (h1 : |s.re - c| ≤ T) (h2 : |s.im| ≤ T) :
    ‖1 + I * (s - c) / T‖ ≤ 3 := by
  have hn : ‖s - c‖ ≤ 2 * T := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    linarith
  calc ‖1 + I * (s - c) / T‖ ≤ ‖(1 : ℂ)‖ + ‖I * (s - c) / T‖ := norm_add_le _ _
    _ = 1 + ‖s - c‖ / T := by
        rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hT.le]
    _ ≤ 1 + 2 * T / T := by gcongr
    _ = 3 := by field_simp; ring

theorem norm_cexp_shift (Y c : ℝ) (s : ℂ) :
    ‖cexp ((s - c) * Y)‖ = Real.exp ((s.re - c) * Y) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The half of the regular part with `Im s ∈ [0, T]`, after the shift. -/
theorem half_regular_le {Q : Finset ℝ} {T a δ' Y Bl Be : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hδ : 0 < δ') (haδ : a + δ' ≤ T) (ha4 : a ≤ 1 / 4) (hδ4 : δ' ≤ 1 / 4) (hY : 0 ≤ Y)
    (hQ0 : ∀ γ ∈ Q, γ ≠ 0 ∧ |γ| < T)
    (hzero : ∀ γ ∈ Q, riemannZeta (rho γ) = 0) (hsimple : ∀ γ ∈ Q, deriv riemannZeta (rho γ) ≠ 0)
    (hZ : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T → (∀ γ ∈ Q, s ≠ rho γ) →
      riemannZeta s ≠ 0)
    (hBl : ∀ y ∈ Icc 0 T, ‖Phi Q (((1 / 2 - δ' : ℝ) : ℂ) + y * I)‖ ≤ Bl)
    (hBe : ∀ x ∈ Icc (1 / 2 - δ') (1 / 2 + a), ‖Phi Q (x : ℂ)‖ ≤ Be ∧
      ‖Phi Q (x + T * I)‖ ≤ Be) :
    ‖∫ y in (0 : ℝ)..T, ((1 - y / T : ℝ) : ℂ) * cexp (I * y * Y) *
        Phi Q (1 / 2 + (a + I * y))‖ ≤
      3 * T * Real.exp (-((a + δ') * Y)) * Bl + 6 * (a + δ') * Be := by
  set ca : ℝ := 1 / 2 + a with hca
  set cl : ℝ := 1 / 2 - δ' with hcl
  set f : ℂ → ℂ := fun s => (1 + I * (s - ca) / T) * cexp ((s - ca) * Y) * PhiR Q s with hf
  have hBl0 : 0 ≤ Bl := (norm_nonneg _).trans (hBl 0 ⟨le_rfl, hT.le⟩)
  have hBe0 : 0 ≤ Be := (norm_nonneg _).trans (hBe cl ⟨le_rfl, by linarith⟩).1
  -- points of the rectangle
  have hrect : ∀ s ∈ [[cl, ca]] ×ℂ [[(0 : ℝ), T]], cl ≤ s.re ∧ s.re ≤ ca ∧ 0 ≤ s.im ∧
      s.im ≤ T := by
    intro s hs
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le hT.le] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
  have hdiff : DifferentiableOn ℂ f ([[cl, ca]] ×ℂ [[(0 : ℝ), T]]) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hrect s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have hk : DifferentiableAt ℂ (fun s : ℂ => (1 + I * (s - ca) / T) * cexp ((s - ca) * Y)) s := by
      fun_prop
    refine hk.mul ?_
    by_cases hp : ∃ γ ∈ Q, s = rho γ
    · obtain ⟨γ, hγ, rfl⟩ := hp
      exact PhiR_differentiableAt_pole hγ (hzero γ hγ) (hsimple γ hγ)
    · push_neg at hp
      have hs0 : s ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
      have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
      exact PhiR_differentiableAt_regular hs0 hs1
        (hZ s h1 h2 (by rw [abs_le]; constructor <;> linarith) hp) hp
  have hedge := right_edge_le hdiff
  -- the right edge is the integral we want
  have hright : ∫ y in (0 : ℝ)..T, f (ca + y * I) =
      ∫ y in (0 : ℝ)..T, ((1 - y / T : ℝ) : ℂ) * cexp (I * y * Y) *
        Phi Q (1 / 2 + (a + I * y)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hnp : ∀ γ ∈ Q, (ca : ℂ) + y * I ≠ rho γ := by
      intro γ _ h
      have := congrArg Complex.re h
      simp [rho, hca] at this
      linarith
    simp only [hf, PhiR_of_not hnp]
    have e1 : (ca : ℂ) + y * I - ca = I * y := by ring
    have e2 : (ca : ℂ) + y * I = 1 / 2 + (a + I * y) := by rw [hca]; push_cast; ring
    rw [e1, e2]
    congr 2
    · push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
  rw [← hright]
  refine hedge.trans ?_
  -- bounds on the other three edges
  have hleft : ‖∫ y in (0 : ℝ)..T, f (cl + y * I)‖ ≤ 3 * Real.exp (-((a + δ') * Y)) * Bl * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hT.le] at hy
    have hnp : ∀ γ ∈ Q, (cl : ℂ) + y * I ≠ rho γ := by
      intro γ _ h
      have := congrArg Complex.re h
      simp [rho, hcl] at this
      linarith
    simp only [hf, PhiR_of_not hnp, norm_mul]
    have k1 : ‖1 + I * ((cl : ℂ) + y * I - ca) / T‖ ≤ 3 := norm_kernel_le hT
      (by simp; rw [abs_le]; constructor <;> linarith) (by simp; rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    have k2 : ‖cexp (((cl : ℂ) + y * I - ca) * Y)‖ = Real.exp (-((a + δ') * Y)) := by
      rw [norm_cexp_shift]; congr 1; simp [hca, hcl]; ring
    rw [k2]
    have k3 := hBl y ⟨hy.1.le, hy.2⟩
    rw [hcl] at k3 ⊢
    have := Real.exp_pos (-((a + δ') * Y))
    calc _ ≤ 3 * Real.exp (-((a + δ') * Y)) * Bl := by gcongr
      _ ≤ _ := le_rfl
  have hbot : ‖∫ x in cl..ca, f (x + (0 : ℝ) * I)‖ ≤ 3 * Be * |ca - cl| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have hnp : ∀ γ ∈ Q, (x : ℂ) + (0 : ℝ) * I ≠ rho γ := by
      intro γ hγ h
      have := congrArg Complex.im h
      simp [rho] at this
      exact (hQ0 γ hγ).1 this.symm
    simp only [hf, PhiR_of_not hnp, norm_mul]
    have k1 : ‖1 + I * ((x : ℂ) + (0 : ℝ) * I - ca) / T‖ ≤ 3 := norm_kernel_le hT
      (by simp; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simp; linarith)
    have k2 : ‖cexp (((x : ℂ) + (0 : ℝ) * I - ca) * Y)‖ ≤ 1 := by
      rw [norm_cexp_shift, Real.exp_le_one_iff]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hY
    have k3 : ‖Phi Q ((x : ℂ) + (0 : ℝ) * I)‖ ≤ Be := by
      simpa using (hBe x ⟨hx.1.le, hx.2⟩).1
    calc _ ≤ 3 * 1 * Be := by gcongr
      _ = 3 * Be := by ring
  have htop : ‖∫ x in cl..ca, f (x + T * I)‖ ≤ 3 * Be * |ca - cl| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have hnp : ∀ γ ∈ Q, (x : ℂ) + T * I ≠ rho γ := by
      intro γ hγ h
      have := congrArg Complex.im h
      simp [rho] at this
      have := (hQ0 γ hγ).2
      rw [← ‹T = γ›, abs_of_pos hT] at this
      exact lt_irrefl _ this
    simp only [hf, PhiR_of_not hnp, norm_mul]
    have k1 : ‖1 + I * ((x : ℂ) + T * I - ca) / T‖ ≤ 3 := norm_kernel_le hT
      (by simp; rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp; rw [abs_of_pos hT])
    have k2 : ‖cexp (((x : ℂ) + T * I - ca) * Y)‖ ≤ 1 := by
      rw [norm_cexp_shift, Real.exp_le_one_iff]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hY
    have k3 := (hBe x ⟨hx.1.le, hx.2⟩).2
    calc _ ≤ 3 * 1 * Be := by gcongr
      _ = 3 * Be := by ring
  have hw : |ca - cl| = a + δ' := by rw [hca, hcl, abs_of_pos (by linarith)]; ring
  have hT' : |T - 0| = T := by rw [sub_zero, abs_of_pos hT]
  rw [hw] at hbot htop
  rw [hT'] at hleft
  have e0 : ∀ x : ℝ, ((x : ℂ) + (0 : ℝ) * I) = (x : ℂ) + (↑(0 : ℝ)) * I := fun x => rfl
  linarith [hleft, hbot, htop]

/-- The regular part of the spectral mean on `Re s = 1/2 + a`. -/
theorem regular_part_le {Q : Finset ℝ} {T a δ' Y Bl Be : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hδ : 0 < δ') (haδ : a + δ' ≤ T) (ha4 : a ≤ 1 / 4) (hδ4 : δ' ≤ 1 / 4) (hY : 0 ≤ Y)
    (hsymm : ∀ γ ∈ Q, -γ ∈ Q) (hQ0 : ∀ γ ∈ Q, γ ≠ 0 ∧ |γ| < T)
    (hzero : ∀ γ ∈ Q, riemannZeta (rho γ) = 0) (hsimple : ∀ γ ∈ Q, deriv riemannZeta (rho γ) ≠ 0)
    (hZ : ∀ s : ℂ, 1 / 2 - δ' ≤ s.re → s.re ≤ 1 / 2 + a → |s.im| ≤ T → (∀ γ ∈ Q, s ≠ rho γ) →
      riemannZeta s ≠ 0)
    (hBl : ∀ y ∈ Icc 0 T, ‖Phi Q (((1 / 2 - δ' : ℝ) : ℂ) + y * I)‖ ≤ Bl)
    (hBe : ∀ x ∈ Icc (1 / 2 - δ') (1 / 2 + a), ‖Phi Q (x : ℂ)‖ ≤ Be ∧
      ‖Phi Q (x + T * I)‖ ≤ Be) :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * Y)) *
        Phi Q (1 / 2 + (a - I * t))‖ ≤
      1 / Real.pi * (3 * T * Real.exp (-((a + δ') * Y)) * Bl + 6 * (a + δ') * Be) := by
  set G : ℝ → ℂ := fun t => (tri T t : ℂ) * cexp (-(I * t * Y)) * Phi Q (1 / 2 + (a - I * t))
    with hG
  set H : ℝ → ℂ := fun y => ((1 - y / T : ℝ) : ℂ) * cexp (I * y * Y) * Phi Q (1 / 2 + (a + I * y))
    with hH
  -- continuity of `G` on the segment
  have hPc : ∀ t ∈ Icc (-T) T, ContinuousAt (fun t : ℝ => Phi Q (1 / 2 + (a - I * t))) t := by
    intro t ht
    have hs : Continuous fun t : ℝ => (1 / 2 : ℂ) + (a - I * t) := by fun_prop
    have hnp : ∀ γ ∈ Q, (1 / 2 : ℂ) + (a - I * t) ≠ rho γ := by
      intro γ _ h
      have := congrArg Complex.re h
      simp [rho] at this
      linarith
    have hre : ((1 / 2 : ℂ) + (a - I * t)).re = 1 / 2 + a := by simp
    have h0 : (1 / 2 : ℂ) + (a - I * t) ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
    have h1 : (1 / 2 : ℂ) + (a - I * t) ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
    have him : |((1 / 2 : ℂ) + (a - I * t)).im| ≤ T := by
      simp only [add_im, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      norm_num
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    refine ContinuousAt.comp (g := Phi Q) ?_ hs.continuousAt
    exact (Phi_differentiableAt h0 h1 (hZ _ (by rw [hre]; linarith) (by rw [hre]) him hnp)
      hnp).continuousAt
  have hGc : ContinuousOn G (Icc (-T) T) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hk : Continuous fun t : ℝ => (tri T t : ℂ) * cexp (-(I * t * Y)) :=
      (continuous_ofReal.comp (tri_continuous T)).mul (by fun_prop)
    exact hk.continuousAt.mul (hPc t ht)
  have hGi1 : IntervalIntegrable G volume (-T) 0 :=
    (hGc.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hT.le)).intervalIntegrable
  have hGi2 : IntervalIntegrable G volume 0 T :=
    (hGc.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have hsplit : ∫ t in Icc (-T) T, G t = (∫ t in (-T)..0, G t) + ∫ t in (0 : ℝ)..T, G t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_add_adjacent_intervals hGi1 hGi2]
  have hneg : ∫ t in (-T)..0, G t = ∫ y in (0 : ℝ)..T, H y := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := T) G
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hT.le] at hy
    simp only [hG, hH, tri_neg, tri_of_mem hT hy.1 hy.2]
    push_cast
    congr 2 <;> ring_nf
  have hpos : ∫ t in (0 : ℝ)..T, G t = (starRingEnd ℂ) (∫ y in (0 : ℝ)..T, H y) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [hG, hH, tri_of_mem hT hy.1.le hy.2, map_mul, Complex.conj_ofReal]
    have e1 : (starRingEnd ℂ) (cexp (I * y * Y)) = cexp (-(I * y * Y)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have e2 : (starRingEnd ℂ) (Phi Q (1 / 2 + (a + I * y))) = Phi Q (1 / 2 + (a - I * y)) := by
      rw [← Phi_conj hsymm]; congr 1
      simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [e1, e2]
  have hJ := half_regular_le (Q := Q) hT ha hδ haδ ha4 hδ4 hY hQ0 hzero hsimple hZ hBl hBe
  rw [hsplit, hneg, hpos, norm_mul, norm_one_div_two_pi]
  have h2 : ‖(∫ y in (0 : ℝ)..T, H y) + (starRingEnd ℂ) (∫ y in (0 : ℝ)..T, H y)‖ ≤
      2 * ‖∫ y in (0 : ℝ)..T, H y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]; ring_nf; exact le_rfl
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖(∫ y in (0 : ℝ)..T, H y) + (starRingEnd ℂ) (∫ y in (0 : ℝ)..T, H y)‖
      ≤ 1 / (2 * Real.pi) * (2 * ‖∫ y in (0 : ℝ)..T, H y‖) := by gcongr
    _ = 1 / Real.pi * ‖∫ y in (0 : ℝ)..T, H y‖ := by field_simp
    _ ≤ _ := by gcongr

end MertensDisproof.MertensLocatedBound
