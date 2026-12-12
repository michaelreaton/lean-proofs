import Feigenbaum.FeigenbaumLanford
import Feigenbaum.FeigenbaumSplit
import Feigenbaum.FeigenbaumSpectrumStatement

/-!
# The invariant splitting and the spectrum at the Feigenbaum fixed point: the proof

`lanford_splitting_theorem : Lanford.LanfordSplittingTheorem` (statement in
`Feigenbaum/FeigenbaumSpectrumStatement.lean`).  It is a consequence of the fields of
`Lanford.IsLanfordFixedPoint` alone, through the abstract results of `Feigenbaum/FeigenbaumSplit.lean`:

* `splitData_of_lanford`: the fields give `SplitData L EL φ v (α²) δ (4/25) (3·10⁸)`;
* `isComplexification_coeff`: `ℓ¹(ℕ, ℂ)` is a complexification of `ℓ¹(ℕ, ℝ)` through the
  coordinatewise inclusion `ofRealC` and the coordinatewise real and imaginary parts.
-/

namespace Feigenbaum

open Set

/-- The fields of Lanford's theorem give the abstract splitting data. -/
theorem splitData_of_lanford {T : X → X} {f : X} {L : X →L[ℝ] X} {v : X} {φ : X →L[ℝ] ℝ}
    {α δ : ℝ} (h : Lanford.IsLanfordFixedPoint T f L v φ α δ) :
    SplitData L EL φ v (α ^ 2) δ (4 / 25) (3 * 10 ^ 8) := by
  obtain ⟨hα1, hα2⟩ := abs_le.mp h.alpha_enclosure
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp h.delta_enclosure
  have hα : 5 / 2 ≤ α := by linarith
  have hα2' : 25 / 4 ≤ α ^ 2 := by nlinarith
  have hδlo : 466 / 100 ≤ δ := by linarith
  have hδhi : δ ≤ 467 / 100 := by linarith
  exact
    { eigen := h.eigen
      E_comp := fun x => by
        rw [EL_apply, EL_apply]
        exact h.normalisation_direction x
      phi_comp := h.dual_eigen
      E_v := by rw [EL_apply]; exact h.eigenvector_tangent
      phi_v := h.dual_normalised
      E_surj := ⟨1, EL_one⟩
      ne := by
        intro heq
        rw [heq] at hδhi
        linarith
      rho_nonneg := by norm_num
      rho_lt_delta := by
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      rho_lt_mu := by
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      decay := fun x hE hφ n => by
        rw [EL_apply] at hE
        exact h.contraction x hE hφ n }

/-! ### `ℓ¹(ℕ, ℂ)` as the complexification of `ℓ¹(ℕ, ℝ)` -/

/-- A real sequence as a complex sequence. -/
noncomputable def ofRealC (a : X) : Lanford.CoeffC :=
  ⟨fun n => ((a n : ℝ) : ℂ), (lp.memℓp a).mono' fun n => by
    rw [Complex.norm_real]⟩

/-- The coordinatewise real part. -/
noncomputable def reC (z : Lanford.CoeffC) : X :=
  ⟨fun n => (z n).re, (lp.memℓp z).mono' fun n => by
    rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _⟩

/-- The coordinatewise imaginary part. -/
noncomputable def imC (z : Lanford.CoeffC) : X :=
  ⟨fun n => (z n).im, (lp.memℓp z).mono' fun n => by
    rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _⟩

theorem ofRealC_apply (a : X) (n : ℕ) : ofRealC a n = ((a n : ℝ) : ℂ) := rfl

theorem reC_apply (z : Lanford.CoeffC) (n : ℕ) : reC z n = (z n).re := rfl

theorem imC_apply (z : Lanford.CoeffC) (n : ℕ) : imC z n = (z n).im := rfl

theorem isComplexification_coeff : IsComplexification ofRealC reC imC where
  ι_add x y := by
    apply lp.ext
    funext n
    rw [lp.coeFn_add, Pi.add_apply, ofRealC_apply, ofRealC_apply, ofRealC_apply, lp.coeFn_add,
      Pi.add_apply]
    push_cast
    rfl
  ι_smul a x := by
    apply lp.ext
    funext n
    rw [lp.coeFn_smul, Pi.smul_apply, ofRealC_apply, ofRealC_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    push_cast
    rfl
  ι_bound := ⟨1, fun x => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [ofRealC_apply, Complex.norm_real]⟩
  re_bound := ⟨1, fun z => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [reC_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _⟩
  im_bound := ⟨1, fun z => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [imC_apply, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _⟩
  decomp z := by
    apply lp.ext
    funext n
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ofRealC_apply, ofRealC_apply,
      reC_apply, imC_apply, smul_eq_mul, mul_comm]
    exact Complex.re_add_im (z n)
  re_apply x y := by
    apply lp.ext
    funext n
    rw [reC_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ofRealC_apply,
      ofRealC_apply, smul_eq_mul]
    simp
  im_apply x y := by
    apply lp.ext
    funext n
    rw [imC_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ofRealC_apply,
      ofRealC_apply, smul_eq_mul]
    simp

theorem extends_of_isComplexificationOf {LC : Lanford.CoeffC →L[ℂ] Lanford.CoeffC}
    {L : X →L[ℝ] X} (h : Lanford.IsComplexificationOf LC L) (x : X) :
    LC (ofRealC x) = ofRealC (L x) := by
  apply lp.ext
  funext n
  exact h x (ofRealC x) (fun _ => rfl) n

theorem isComplexificationOf_extendOp (L : X →L[ℝ] X) :
    Lanford.IsComplexificationOf (isComplexification_coeff.extendOp L) L := by
  intro a ac hac n
  have e : ac = ofRealC a := by
    apply lp.ext
    funext m
    exact hac m
  rw [e, isComplexification_coeff.extendOp_ι]
  rfl

/-- The splitting and the spectrum, with the subspaces named: `N = tangentSub EL` and
`W = stableSub EL φ`. -/
theorem lanford_splitting_explicit {T : X → X} {f : X} {L : X →L[ℝ] X} {v : X}
    {φ : X →L[ℝ] ℝ} {α δ : ℝ} (h : Lanford.IsLanfordFixedPoint T f L v φ α δ) :
    ∃ u : X, Lanford.IsLanfordSplitting L v φ α δ (tangentSub EL) (stableSub EL φ) u := by
  have hS := splitData_of_lanford h
  obtain ⟨u, e, hMu, hEu, hφu, he1, he2, he3⟩ := hS.exists_splitEquiv
  refine ⟨u, ?_⟩
  exact
    { mem_tangent := fun x => by
        rw [mem_tangentSub, EL_apply]; rfl
      mem_stable := fun x => by
        rw [mem_stableSub, EL_apply]; rfl
      tangent_closed := isClosed_tangentSub EL
      stable_closed := isClosed_stableSub EL φ
      tangent_invariant := fun x hx => hS.map_mem_tangentSub hx
      stable_invariant := fun x hx => hS.map_mem_stableSub hx
      tangent_sum := hS.span_sup_stableSub
      tangent_inter := hS.span_inf_stableSub
      transverse_eigen := hMu
      transverse_normalised := by
        have h1 := hEu
        rwa [EL_apply] at h1
      transverse_dual := hφu
      splitting := ⟨e, fun x => by
          obtain ⟨a1, a2, a3⟩ := he1 x
          refine ⟨?_, a2, ?_⟩
          · rw [a1, EL_apply]; rfl
          · rw [a3, EL_apply]; rfl, he2, he3⟩
      spectrum_real := hS.spectrum_subset
      spectrum_real_mem := ⟨hS.mu_mem_spectrum, hS.delta_mem_spectrum⟩
      complexification_exists := ⟨_, isComplexificationOf_extendOp L⟩
      spectrum_complex := fun LC hLC => by
        have := hS.spectrum_complexification isComplexification_coeff
          (extends_of_isComplexificationOf hLC)
        simpa using this }

/-- **The invariant splitting and the spectrum at the Feigenbaum fixed point.**  The statement
of `Feigenbaum/FeigenbaumSpectrumStatement.lean`. -/
theorem lanford_splitting_theorem : Lanford.LanfordSplittingTheorem := by
  intro T f L v φ α δ h
  obtain ⟨u, hu⟩ := lanford_splitting_explicit h
  exact ⟨tangentSub EL, stableSub EL φ, u, hu⟩

end Feigenbaum
