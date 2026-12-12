import Feigenbaum.FeigenbaumHyp

/-!
# The invariant splitting and the spectrum of an operator with two unstable eigenvalues

Abstract functional analysis; nothing here is specific to the Feigenbaum operator.

`M` is a bounded operator on a Banach space `Z` over a nontrivially normed field `𝕜` (`ℝ` or
`ℂ` in the applications) with the data `SplitData M E φ v μ δ ρ C`:

* functionals `E`, `φ` with `E ∘ M = μ • E`, `φ ∘ M = δ • φ`;
* an eigenvector `v`, `M v = δ • v`, `E v = 0`, `φ v = 1`; `E` is not zero; `δ ≠ μ`;
* on `W = ker E ⊓ ker φ` the powers decay: `‖Mⁿ x‖ ≤ C ρⁿ ‖x‖`, with `ρ < ‖δ‖`, `ρ < ‖μ‖`.

Results:

* `tangentSub E = ker E` and `stableSub E φ = ker E ⊓ ker φ` are closed `M`-invariant
  submodules, and `ker E = 𝕜 v ⊕ W` (`span_sup_stableSub`, `span_inf_stableSub`);
* `SplitData.neumann`: `z - M` is invertible on `W` for `‖z‖ > ρ` (Neumann series);
* `SplitData.exists_eigenvector`: there is a `μ`-eigenvector `u` with `E u = 1`, `φ u = 0`;
* `SplitData.exists_splitEquiv`: `Z ≃ 𝕜 × 𝕜 × W` as topological vector spaces, carrying `M` to
  `(a, b, w) ↦ (μ a, δ b, M w)`: the invariant topological direct sum `Z = 𝕜 u ⊕ 𝕜 v ⊕ W`;
* `SplitData.spectrum_subset`, `mu_mem_spectrum`, `delta_mem_spectrum`:
  `spectrum 𝕜 M ⊆ {μ, δ} ∪ closedBall 0 ρ`, and `μ`, `δ` belong to it.  Here `spectrum 𝕜 M` is
  Mathlib's spectrum in the Banach algebra `Z →L[𝕜] Z` of bounded operators: the set of `z`
  for which `z - M` has no bounded two-sided inverse.

The second half treats complexifications.  `IsComplexification ι re im` says that the complex
Banach space `Z` is a complexification of the real space `V`: every `z` is `ι x + i ι y` for
unique `x = re z`, `y = im z` depending boundedly on `z`.  `SplitData.complexify` transfers the
data from a real operator `L` to any complex-linear bounded `LC` with `LC ∘ ι = ι ∘ L`, so the
spectrum statement holds for the complexification of `L`.
-/

namespace Feigenbaum

open Filter Topology

section Abstract

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The hypotheses of the two-unstable-eigenvalue splitting. -/
structure SplitData (M : Z →L[𝕜] Z) (E φ : Z →L[𝕜] 𝕜) (v : Z) (μ δ : 𝕜) (ρ C : ℝ) : Prop where
  eigen : M v = δ • v
  E_comp : ∀ x, E (M x) = μ * E x
  phi_comp : ∀ x, φ (M x) = δ * φ x
  E_v : E v = 0
  phi_v : φ v = 1
  E_surj : ∃ u₁, E u₁ = 1
  ne : δ ≠ μ
  rho_nonneg : 0 ≤ ρ
  rho_lt_delta : ρ < ‖δ‖
  rho_lt_mu : ρ < ‖μ‖
  decay : ∀ x, E x = 0 → φ x = 0 → ∀ n : ℕ, ‖(M ^ n) x‖ ≤ C * ρ ^ n * ‖x‖

/-- The kernel of `E`: in the application, the tangent space of the normalised maps. -/
def tangentSub (E : Z →L[𝕜] 𝕜) : Submodule 𝕜 Z := LinearMap.ker (E : Z →ₗ[𝕜] 𝕜)

/-- `ker E ⊓ ker φ`: in the application, the stable subspace. -/
def stableSub (E φ : Z →L[𝕜] 𝕜) : Submodule 𝕜 Z :=
  LinearMap.ker (E : Z →ₗ[𝕜] 𝕜) ⊓ LinearMap.ker (φ : Z →ₗ[𝕜] 𝕜)

theorem mem_tangentSub {E : Z →L[𝕜] 𝕜} {x : Z} : x ∈ tangentSub E ↔ E x = 0 := by
  simp [tangentSub]

theorem mem_stableSub {E φ : Z →L[𝕜] 𝕜} {x : Z} : x ∈ stableSub E φ ↔ E x = 0 ∧ φ x = 0 := by
  simp [stableSub]

theorem isClosed_tangentSub (E : Z →L[𝕜] 𝕜) : IsClosed (tangentSub E : Set Z) :=
  E.isClosed_ker

theorem isClosed_stableSub (E φ : Z →L[𝕜] 𝕜) : IsClosed (stableSub E φ : Set Z) := by
  have h : (stableSub E φ : Set Z)
      = (LinearMap.ker (E : Z →ₗ[𝕜] 𝕜) : Set Z) ∩ (LinearMap.ker (φ : Z →ₗ[𝕜] 𝕜) : Set Z) := rfl
  rw [h]
  exact E.isClosed_ker.inter φ.isClosed_ker

theorem stableSub_le_tangentSub (E φ : Z →L[𝕜] 𝕜) : stableSub E φ ≤ tangentSub E :=
  inf_le_left

theorem clm_pow_succ_apply (D : Z →L[𝕜] Z) (n : ℕ) (x : Z) :
    (D ^ (n + 1)) x = D ((D ^ n) x) := by
  rw [pow_succ']; rfl

theorem clm_pow_succ_apply' (D : Z →L[𝕜] Z) (n : ℕ) (x : Z) :
    (D ^ (n + 1)) x = (D ^ n) (D x) := by
  rw [pow_succ]; rfl

namespace SplitData

variable {M : Z →L[𝕜] Z} {E φ : Z →L[𝕜] 𝕜} {v : Z} {μ δ : 𝕜} {ρ C : ℝ}

theorem delta_ne_zero (h : SplitData M E φ v μ δ ρ C) : δ ≠ 0 := by
  intro h0
  have := h.rho_lt_delta
  rw [h0, norm_zero] at this
  exact absurd h.rho_nonneg (not_le.mpr this)

theorem mu_ne_zero (h : SplitData M E φ v μ δ ρ C) : μ ≠ 0 := by
  intro h0
  have := h.rho_lt_mu
  rw [h0, norm_zero] at this
  exact absurd h.rho_nonneg (not_le.mpr this)

theorem v_ne_zero (h : SplitData M E φ v μ δ ρ C) : v ≠ 0 := by
  intro h0
  have := h.phi_v
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- `ker E` is `M`-invariant. -/
theorem map_mem_tangentSub (h : SplitData M E φ v μ δ ρ C) {x : Z} (hx : x ∈ tangentSub E) :
    M x ∈ tangentSub E := by
  rw [mem_tangentSub] at hx ⊢
  rw [h.E_comp, hx, mul_zero]

/-- `W = ker E ⊓ ker φ` is `M`-invariant. -/
theorem map_mem_stableSub (h : SplitData M E φ v μ δ ρ C) {x : Z} (hx : x ∈ stableSub E φ) :
    M x ∈ stableSub E φ := by
  rw [mem_stableSub] at hx ⊢
  rw [h.E_comp, h.phi_comp, hx.1, hx.2, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

theorem tangentSub_mem_invtSubmodule (h : SplitData M E φ v μ δ ρ C) :
    tangentSub E ∈ Module.End.invtSubmodule (M : Z →ₗ[𝕜] Z) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  exact h.map_mem_tangentSub hx

theorem stableSub_mem_invtSubmodule (h : SplitData M E φ v μ δ ρ C) :
    stableSub E φ ∈ Module.End.invtSubmodule (M : Z →ₗ[𝕜] Z) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  exact h.map_mem_stableSub hx

theorem pow_mem_stableSub (h : SplitData M E φ v μ δ ρ C) {x : Z} (hx : x ∈ stableSub E φ)
    (n : ℕ) : (M ^ n) x ∈ stableSub E φ := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [clm_pow_succ_apply]; exact h.map_mem_stableSub ih

/-- The component of `x ∈ ker E` along `W`. -/
theorem sub_smul_mem_stableSub (h : SplitData M E φ v μ δ ρ C) {x : Z} (hx : x ∈ tangentSub E) :
    x - φ x • v ∈ stableSub E φ := by
  rw [mem_tangentSub] at hx
  rw [mem_stableSub]
  constructor
  · rw [map_sub, map_smul, hx, h.E_v, smul_zero, sub_zero]
  · rw [map_sub, map_smul, h.phi_v, smul_eq_mul, mul_one, sub_self]

/-- `ker E = 𝕜 v + W`. -/
theorem span_sup_stableSub (h : SplitData M E φ v μ δ ρ C) :
    Submodule.span 𝕜 {v} ⊔ stableSub E φ = tangentSub E := by
  apply le_antisymm
  · refine sup_le ?_ (stableSub_le_tangentSub E φ)
    rw [Submodule.span_singleton_le_iff_mem, mem_tangentSub]
    exact h.E_v
  · intro x hx
    have e : x = φ x • v + (x - φ x • v) := by abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (h.sub_smul_mem_stableSub hx)

/-- `𝕜 v ∩ W = 0`. -/
theorem span_inf_stableSub (h : SplitData M E φ v μ δ ρ C) :
    Submodule.span 𝕜 {v} ⊓ stableSub E φ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
  have h2 := (mem_stableSub.mp hx2).2
  rw [map_smul, h.phi_v, smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul]
  exact Submodule.zero_mem _

/-- On `W`, an eigenvector for an eigenvalue of modulus `> ρ` vanishes. -/
theorem eq_zero_of_eigen (h : SplitData M E φ v μ δ ρ C) {z : 𝕜} (hz : ρ < ‖z‖) {w : Z}
    (hw : w ∈ stableSub E φ) (hMw : M w = z • w) : w = 0 := by
  obtain ⟨hE, hφ⟩ := mem_stableSub.mp hw
  have hpow : ∀ n : ℕ, (M ^ n) w = z ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn => rw [clm_pow_succ_apply, ihn, map_smul, hMw, smul_smul, pow_succ]
  by_contra hw0
  refine no_decay_of_growth (norm_pos_iff.mpr hw0) h.rho_nonneg hz (C := C) fun n => ?_
  have h1 := h.decay w hE hφ n
  rwa [hpow, norm_smul, norm_pow] at h1

/-- The eigenvector of `μ` normalised by `E u = 1` is unique. -/
theorem eigenvector_unique (h : SplitData M E φ v μ δ ρ C) {u u' : Z} (hu : M u = μ • u)
    (hEu : E u = 1) (hu' : M u' = μ • u') (hEu' : E u' = 1) : u = u' := by
  have hφ0 : ∀ y, M y = μ • y → φ y = 0 := by
    intro y hy
    have h1 := h.phi_comp y
    rw [hy, map_smul, smul_eq_mul] at h1
    have h2 : (μ - δ) * φ y = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm h.ne))
  have hw : u - u' ∈ stableSub E φ := by
    rw [mem_stableSub]
    exact ⟨by rw [map_sub, hEu, hEu', sub_self], by rw [map_sub, hφ0 u hu, hφ0 u' hu', sub_self]⟩
  have hM : M (u - u') = μ • (u - u') := by rw [map_sub, hu, hu', smul_sub]
  exact sub_eq_zero.mp (h.eq_zero_of_eigen h.rho_lt_mu hw hM)

/-- The component of any `x` along `W`, given the `μ`-eigenvector `u`. -/
theorem proj_mem_stableSub (h : SplitData M E φ v μ δ ρ C) {u : Z} (hEu : E u = 1)
    (hφu : φ u = 0) (x : Z) : x - E x • u - φ x • v ∈ stableSub E φ := by
  rw [mem_stableSub]
  constructor
  · rw [map_sub, map_sub, map_smul, map_smul, hEu, h.E_v, smul_zero, smul_eq_mul, mul_one,
      sub_self, sub_zero]
  · rw [map_sub, map_sub, map_smul, map_smul, hφu, h.phi_v, smul_zero, smul_eq_mul, mul_one,
      sub_zero, sub_self]

variable [CompleteSpace Z]

/-- **Neumann series on the stable subspace.**  For `‖z‖ > ρ` and `b ∈ W` the equation
`z w - M w = b` has a solution `w ∈ W`. -/
theorem neumann (h : SplitData M E φ v μ δ ρ C) {z : 𝕜} (hz : ρ < ‖z‖) {b : Z}
    (hb : b ∈ stableSub E φ) : ∃ w ∈ stableSub E φ, z • w - M w = b := by
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt h.rho_nonneg hz
  have hzne : z ≠ 0 := norm_pos_iff.mp hz0
  obtain ⟨hbE, hbφ⟩ := mem_stableSub.mp hb
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → Z, ∀ n, a n = (z⁻¹) ^ (n + 1) • (M ^ n) b := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ρ / ‖z‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqdef]; exact div_nonneg h.rho_nonneg hz0.le
  have hq1 : q < 1 := by rw [hqdef, div_lt_one hz0]; exact hz
  have habound : ∀ n, ‖a n‖ ≤ ‖z‖⁻¹ * (C * ‖b‖) * q ^ n := by
    intro n
    rw [hadef, norm_smul, norm_pow, norm_inv]
    have h1 := h.decay b hbE hbφ n
    have h2 : (‖z‖⁻¹) ^ (n + 1) * ‖(M ^ n) b‖ ≤ (‖z‖⁻¹) ^ (n + 1) * (C * ρ ^ n * ‖b‖) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hqdef, div_pow, div_eq_mul_inv, ← inv_pow]
    ring
  have hasum : Summable a :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _) habound
  have hmem : ∀ n, a n ∈ stableSub E φ := by
    intro n
    rw [hadef]
    exact Submodule.smul_mem _ _ (h.pow_mem_stableSub hb n)
  refine ⟨∑' n, a n, ?_, ?_⟩
  · rw [mem_stableSub]
    constructor
    · rw [E.map_tsum hasum]
      have : ∀ n, E (a n) = 0 := fun n => (mem_stableSub.mp (hmem n)).1
      simp [this]
    · rw [φ.map_tsum hasum]
      have : ∀ n, φ (a n) = 0 := fun n => (mem_stableSub.mp (hmem n)).2
      simp [this]
  · have hstep : ∀ n, M (a n) = z • a (n + 1) := by
      intro n
      rw [hadef, hadef, map_smul, ← clm_pow_succ_apply, smul_smul]
      congr 1
      rw [pow_succ (z⁻¹) (n + 1)]
      field_simp
    have h0 : a 0 = z⁻¹ • b := by rw [hadef]; simp
    have hsplit := hasum.tsum_eq_zero_add
    have hM : M (∑' n, a n) = z • ∑' n, a (n + 1) := by
      rw [M.map_tsum hasum]
      have : (fun n => M (a n)) = fun n => z • a (n + 1) := funext hstep
      rw [this, tsum_const_smul'']
    rw [hM, hsplit, h0, smul_add, smul_smul, mul_inv_cancel₀ hzne, one_smul]
    abel

/-- **The eigenvector of the transverse eigenvalue `μ`.**  There is `u` with `M u = μ • u`,
`E u = 1` and `φ u = 0`. -/
theorem exists_eigenvector (h : SplitData M E φ v μ δ ρ C) :
    ∃ u, M u = μ • u ∧ E u = 1 ∧ φ u = 0 := by
  obtain ⟨u₁, hu₁⟩ := h.E_surj
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = u₁ - φ u₁ • v := ⟨_, rfl⟩
  have hEu₀ : E u₀ = 1 := by rw [hu₀, map_sub, map_smul, h.E_v, smul_zero, sub_zero, hu₁]
  have hφu₀ : φ u₀ = 0 := by
    rw [hu₀, map_sub, map_smul, h.phi_v, smul_eq_mul, mul_one, sub_self]
  -- `b = μ u₀ - M u₀ ∈ W`
  have hb : μ • u₀ - M u₀ ∈ stableSub E φ := by
    rw [mem_stableSub]
    constructor
    · rw [map_sub, map_smul, h.E_comp, hEu₀, smul_eq_mul, sub_self]
    · rw [map_sub, map_smul, h.phi_comp, hφu₀, smul_zero, mul_zero, sub_zero]
  obtain ⟨w, hw, hwb⟩ := h.neumann h.rho_lt_mu hb
  obtain ⟨hwE, hwφ⟩ := mem_stableSub.mp hw
  refine ⟨u₀ - w, ?_, ?_, ?_⟩
  · have e : M (u₀ - w) = μ • (u₀ - w) + ((μ • w - M w) - (μ • u₀ - M u₀)) := by
      rw [map_sub, smul_sub]; abel
    rw [e, hwb, sub_self, add_zero]
  · rw [map_sub, hEu₀, hwE, sub_zero]
  · rw [map_sub, hφu₀, hwφ, sub_zero]

/-- **The invariant topological splitting `Z = 𝕜 u ⊕ 𝕜 v ⊕ W`.**  There are a `μ`-eigenvector
`u` and a continuous linear equivalence `e : Z ≃ 𝕜 × 𝕜 × W`, `e x = (E x, φ x, x - E x u - φ x v)`
with inverse `(a, b, w) ↦ a u + b v + w`, which carries `M` to `(a, b, w) ↦ (μ a, δ b, M w)`. -/
theorem exists_splitEquiv (h : SplitData M E φ v μ δ ρ C) :
    ∃ (u : Z) (e : Z ≃L[𝕜] 𝕜 × 𝕜 × stableSub E φ), M u = μ • u ∧ E u = 1 ∧ φ u = 0 ∧
      (∀ x, (e x).1 = E x ∧ (e x).2.1 = φ x ∧ ((e x).2.2 : Z) = x - E x • u - φ x • v) ∧
      (∀ (a b : 𝕜) (w : stableSub E φ), e.symm (a, b, w) = a • u + b • v + (w : Z)) ∧
      (∀ x, (e (M x)).1 = μ * (e x).1 ∧ (e (M x)).2.1 = δ * (e x).2.1 ∧
        ((e (M x)).2.2 : Z) = M ((e x).2.2 : Z)) := by
  obtain ⟨u, hMu, hEu, hφu⟩ := h.exists_eigenvector
  let P : Z →L[𝕜] Z :=
    ContinuousLinearMap.id 𝕜 Z - E.smulRight u - φ.smulRight v
  have hP : ∀ x, P x = x - E x • u - φ x • v := fun x => rfl
  let PW : Z →L[𝕜] stableSub E φ :=
    P.codRestrict (stableSub E φ) (fun x => by rw [hP]; exact h.proj_mem_stableSub hEu hφu x)
  have hPW : ∀ x, ((PW x : stableSub E φ) : Z) = x - E x • u - φ x • v := fun x => rfl
  let f₁ : Z →L[𝕜] 𝕜 × 𝕜 × stableSub E φ := E.prod (φ.prod PW)
  let f₂ : 𝕜 × 𝕜 × stableSub E φ →L[𝕜] Z :=
    ((ContinuousLinearMap.fst 𝕜 𝕜 (𝕜 × stableSub E φ)).smulRight u)
      + ((ContinuousLinearMap.fst 𝕜 𝕜 (stableSub E φ)).comp
          (ContinuousLinearMap.snd 𝕜 𝕜 (𝕜 × stableSub E φ))).smulRight v
      + (stableSub E φ).subtypeL.comp ((ContinuousLinearMap.snd 𝕜 𝕜 (stableSub E φ)).comp
          (ContinuousLinearMap.snd 𝕜 𝕜 (𝕜 × stableSub E φ)))
  have hf₁ : ∀ x, f₁ x = (E x, φ x, PW x) := fun x => rfl
  have hf₂ : ∀ (a b : 𝕜) (w : stableSub E φ), f₂ (a, b, w) = a • u + b • v + (w : Z) :=
    fun a b w => rfl
  have h₁ : Function.LeftInverse f₂ f₁ := by
    intro x
    rw [hf₁, hf₂, hPW]
    abel
  have h₂ : Function.RightInverse f₂ f₁ := by
    rintro ⟨a, b, w⟩
    obtain ⟨hwE, hwφ⟩ := mem_stableSub.mp w.2
    have e1 : E (a • u + b • v + (w : Z)) = a := by
      rw [map_add, map_add, map_smul, map_smul, hEu, h.E_v, hwE]; simp
    have e2 : φ (a • u + b • v + (w : Z)) = b := by
      rw [map_add, map_add, map_smul, map_smul, hφu, h.phi_v, hwφ]; simp
    rw [hf₂, hf₁]
    refine Prod.ext e1 (Prod.ext e2 (Subtype.ext ?_))
    change ((PW (a • u + b • v + (w : Z)) : stableSub E φ) : Z) = (w : Z)
    rw [hPW, e1, e2]
    abel
  refine ⟨u, ContinuousLinearEquiv.equivOfInverse f₁ f₂ h₁ h₂, hMu, hEu, hφu, ?_, ?_, ?_⟩
  · intro x
    exact ⟨rfl, rfl, rfl⟩
  · intro a b w
    rfl
  · intro x
    refine ⟨h.E_comp x, h.phi_comp x, ?_⟩
    change ((PW (M x) : stableSub E φ) : Z) = M ((PW x : stableSub E φ) : Z)
    rw [hPW, hPW, h.E_comp, h.phi_comp, map_sub, map_sub, map_smul, map_smul, hMu, h.eigen,
      smul_smul, smul_smul, mul_comm (E x) μ, mul_comm (φ x) δ]

/-- `z - M` is invertible in the algebra of bounded operators for `‖z‖ > ρ`, `z ≠ μ`, `z ≠ δ`. -/
theorem isUnit_resolvent (h : SplitData M E φ v μ δ ρ C) {z : 𝕜} (hz : ρ < ‖z‖) (hzμ : z ≠ μ)
    (hzδ : z ≠ δ) : IsUnit (algebraMap 𝕜 (Z →L[𝕜] Z) z - M) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have happ : ∀ x, (algebraMap 𝕜 (Z →L[𝕜] Z) z - M) x = z • x - M x := fun x => rfl
  obtain ⟨u, hMu, hEu, hφu⟩ := h.exists_eigenvector
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [happ] at hx
    have hMx : M x = z • x := (sub_eq_zero.mp hx).symm
    have hE : E x = 0 := by
      have h1 := h.E_comp x
      rw [hMx, map_smul, smul_eq_mul] at h1
      have h2 : (z - μ) * E x = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hzμ)
    have hφ : φ x = 0 := by
      have h1 := h.phi_comp x
      rw [hMx, map_smul, smul_eq_mul] at h1
      have h2 : (z - δ) * φ x = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hzδ)
    exact h.eq_zero_of_eigen hz (mem_stableSub.mpr ⟨hE, hφ⟩) hMx
  · intro y
    obtain ⟨w, -, hw⟩ := h.neumann hz (h.proj_mem_stableSub hEu hφu y)
    have h1 : z - μ ≠ 0 := sub_ne_zero.mpr hzμ
    have h2 : z - δ ≠ 0 := sub_ne_zero.mpr hzδ
    refine ⟨((z - μ)⁻¹ * E y) • u + ((z - δ)⁻¹ * φ y) • v + w, ?_⟩
    rw [happ, map_add, map_add, map_smul, map_smul, hMu, h.eigen]
    have e : z • (((z - μ)⁻¹ * E y) • u + ((z - δ)⁻¹ * φ y) • v + w)
          - (((z - μ)⁻¹ * E y) • μ • u + ((z - δ)⁻¹ * φ y) • δ • v + M w)
        = ((z - μ) * ((z - μ)⁻¹ * E y)) • u + ((z - δ) * ((z - δ)⁻¹ * φ y)) • v
          + (z • w - M w) := by
      simp only [smul_add, smul_smul, sub_mul, sub_smul]
      rw [mul_comm ((z - μ)⁻¹ * E y) μ, mul_comm ((z - δ)⁻¹ * φ y) δ]
      abel
    rw [e, hw, mul_inv_cancel_left₀ h1, mul_inv_cancel_left₀ h2]
    abel

/-- **The spectrum.**  In the Banach algebra of bounded operators,
`spectrum 𝕜 M ⊆ {μ, δ} ∪ closedBall 0 ρ`. -/
theorem spectrum_subset (h : SplitData M E φ v μ δ ρ C) :
    spectrum 𝕜 M ⊆ {μ, δ} ∪ Metric.closedBall (0 : 𝕜) ρ := by
  intro z hz
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    mem_closedBall_zero_iff, not_le] at hcon
  exact (spectrum.mem_iff.mp hz) (h.isUnit_resolvent hcon.2 hcon.1.1 hcon.1.2)

theorem mem_spectrum_of_eigen {z : 𝕜} {x : Z} (hx : x ≠ 0) (hMx : M x = z • x) :
    z ∈ spectrum 𝕜 M := by
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  intro hbij
  have h0 : (algebraMap 𝕜 (Z →L[𝕜] Z) z - M) x = 0 := by
    change z • x - M x = 0
    rw [hMx, sub_self]
  exact hx (hbij.1 (h0.trans (map_zero _).symm))

/-- `δ` is in the spectrum. -/
theorem delta_mem_spectrum (h : SplitData M E φ v μ δ ρ C) : δ ∈ spectrum 𝕜 M :=
  mem_spectrum_of_eigen h.v_ne_zero h.eigen

/-- `μ` is in the spectrum. -/
theorem mu_mem_spectrum (h : SplitData M E φ v μ δ ρ C) : μ ∈ spectrum 𝕜 M := by
  obtain ⟨u, hMu, hEu, -⟩ := h.exists_eigenvector
  refine mem_spectrum_of_eigen ?_ hMu
  intro h0
  rw [h0, map_zero] at hEu
  exact zero_ne_one hEu

end SplitData

end Abstract

/-! ### Complexification -/

section Complexification

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The complex Banach space `Z` is a complexification of the real space `V`: `ι : V → Z` is
real-linear and bounded, and every `z : Z` is `ι x + i ι y` for unique `x = re z`, `y = im z`,
which depend boundedly on `z`. -/
structure IsComplexification (ι : V → Z) (re im : Z → V) : Prop where
  ι_add : ∀ x y, ι (x + y) = ι x + ι y
  ι_smul : ∀ (a : ℝ) (x : V), ι (a • x) = (a : ℂ) • ι x
  ι_bound : ∃ c : ℝ, ∀ x, ‖ι x‖ ≤ c * ‖x‖
  re_bound : ∃ c : ℝ, ∀ z, ‖re z‖ ≤ c * ‖z‖
  im_bound : ∃ c : ℝ, ∀ z, ‖im z‖ ≤ c * ‖z‖
  decomp : ∀ z, ι (re z) + Complex.I • ι (im z) = z
  re_apply : ∀ x y, re (ι x + Complex.I • ι y) = x
  im_apply : ∀ x y, im (ι x + Complex.I • ι y) = y

namespace IsComplexification

variable {ι : V → Z} {re im : Z → V}

theorem ι_zero (h : IsComplexification ι re im) : ι 0 = 0 := by
  have := h.ι_add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem ι_neg (h : IsComplexification ι re im) (x : V) : ι (-x) = -ι x := by
  have := h.ι_add x (-x)
  rw [add_neg_cancel, h.ι_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem ι_sub (h : IsComplexification ι re im) (x y : V) : ι (x - y) = ι x - ι y := by
  rw [sub_eq_add_neg, h.ι_add, h.ι_neg, sub_eq_add_neg]

theorem re_ι (h : IsComplexification ι re im) (x : V) : re (ι x) = x := by
  have := h.re_apply x 0
  rwa [h.ι_zero, smul_zero, add_zero] at this

theorem im_ι (h : IsComplexification ι re im) (x : V) : im (ι x) = 0 := by
  have := h.im_apply x 0
  rwa [h.ι_zero, smul_zero, add_zero] at this

theorem re_add (h : IsComplexification ι re im) (z z' : Z) : re (z + z') = re z + re z' := by
  have e : z + z' = ι (re z + re z') + Complex.I • ι (im z + im z') := by
    rw [h.ι_add, h.ι_add, smul_add]
    conv_lhs => rw [← h.decomp z, ← h.decomp z']
    abel
  conv_lhs => rw [e]
  rw [h.re_apply]

theorem im_add (h : IsComplexification ι re im) (z z' : Z) : im (z + z') = im z + im z' := by
  have e : z + z' = ι (re z + re z') + Complex.I • ι (im z + im z') := by
    rw [h.ι_add, h.ι_add, smul_add]
    conv_lhs => rw [← h.decomp z, ← h.decomp z']
    abel
  conv_lhs => rw [e]
  rw [h.im_apply]

theorem smul_eq (h : IsComplexification ι re im) (c : ℂ) (z : Z) :
    c • z = ι (c.re • re z - c.im • im z) + Complex.I • ι (c.im • re z + c.re • im z) := by
  rw [h.ι_sub, h.ι_add, h.ι_smul, h.ι_smul, h.ι_smul, h.ι_smul]
  conv_lhs => rw [← h.decomp z, ← Complex.re_add_im c]
  simp only [smul_add, add_smul, smul_smul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e1 : (c.im : ℂ) * Complex.I * Complex.I = -(c.im : ℂ) := by
    rw [mul_assoc, hI, mul_neg_one]
  rw [add_mul, e1, add_smul, neg_smul, mul_comm Complex.I (c.im : ℂ),
    mul_comm Complex.I (c.re : ℂ)]
  abel

theorem re_smul (h : IsComplexification ι re im) (c : ℂ) (z : Z) :
    re (c • z) = c.re • re z - c.im • im z := by
  rw [h.smul_eq c z, h.re_apply]

theorem im_smul (h : IsComplexification ι re im) (c : ℂ) (z : Z) :
    im (c • z) = c.im • re z + c.re • im z := by
  rw [h.smul_eq c z, h.im_apply]

theorem ι_continuous (h : IsComplexification ι re im) : Continuous ι := by
  obtain ⟨c, hc⟩ := h.ι_bound
  let f : V →ₗ[ℝ] Z :=
    { toFun := ι
      map_add' := h.ι_add
      map_smul' := fun a x => by rw [h.ι_smul]; rfl }
  exact (f.mkContinuous c hc).continuous

theorem re_continuous (h : IsComplexification ι re im) : Continuous re := by
  obtain ⟨c, hc⟩ := h.re_bound
  let f : Z →ₗ[ℝ] V :=
    { toFun := re
      map_add' := h.re_add
      map_smul' := fun a z => by
        have := h.re_smul (a : ℂ) z
        simpa using this }
  exact (f.mkContinuous c hc).continuous

theorem im_continuous (h : IsComplexification ι re im) : Continuous im := by
  obtain ⟨c, hc⟩ := h.im_bound
  let f : Z →ₗ[ℝ] V :=
    { toFun := im
      map_add' := h.im_add
      map_smul' := fun a z => by
        have := h.im_smul (a : ℂ) z
        simpa using this }
  exact (f.mkContinuous c hc).continuous

/-- The complex-linear extension of a real functional. -/
noncomputable def extendFunctional (h : IsComplexification ι re im) (ℓ : V →L[ℝ] ℝ) :
    Z →L[ℂ] ℂ where
  toFun z := (ℓ (re z) : ℂ) + Complex.I * (ℓ (im z) : ℂ)
  map_add' z z' := by
    rw [h.re_add, h.im_add, map_add, map_add]
    push_cast
    ring
  map_smul' c z := by
    rw [h.re_smul, h.im_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, RingHom.id_apply]
    push_cast
    conv_rhs => rw [← Complex.re_add_im c]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(c.im : ℂ) * (ℓ (im z) : ℂ)) * hI
  cont := by
    have h1 : Continuous fun z => ((ℓ (re z) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (ℓ.continuous.comp h.re_continuous)
    have h2 : Continuous fun z => ((ℓ (im z) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (ℓ.continuous.comp h.im_continuous)
    exact h1.add (continuous_const.mul h2)

theorem extendFunctional_apply (h : IsComplexification ι re im) (ℓ : V →L[ℝ] ℝ) (z : Z) :
    h.extendFunctional ℓ z = (ℓ (re z) : ℂ) + Complex.I * (ℓ (im z) : ℂ) := rfl

theorem extendFunctional_eq_zero (h : IsComplexification ι re im) (ℓ : V →L[ℝ] ℝ) (z : Z) :
    h.extendFunctional ℓ z = 0 ↔ ℓ (re z) = 0 ∧ ℓ (im z) = 0 := by
  rw [extendFunctional_apply]
  constructor
  · intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact ⟨hre, him⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- The complex-linear extension of a real operator: `ι x + i ι y ↦ ι (L x) + i ι (L y)`. -/
noncomputable def extendOp (h : IsComplexification ι re im) (L : V →L[ℝ] V) : Z →L[ℂ] Z where
  toFun z := ι (L (re z)) + Complex.I • ι (L (im z))
  map_add' z z' := by
    rw [h.re_add, h.im_add, map_add, map_add, h.ι_add, h.ι_add, smul_add]
    abel
  map_smul' c z := by
    rw [h.re_smul, h.im_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    have e := h.smul_eq c (ι (L (re z)) + Complex.I • ι (L (im z)))
    rw [h.re_apply, h.im_apply] at e
    exact e.symm
  cont := by
    have h1 : Continuous fun z => ι (L (re z)) :=
      h.ι_continuous.comp (L.continuous.comp h.re_continuous)
    have h2 : Continuous fun z => ι (L (im z)) :=
      h.ι_continuous.comp (L.continuous.comp h.im_continuous)
    exact h1.add (h2.const_smul _)

theorem extendOp_apply (h : IsComplexification ι re im) (L : V →L[ℝ] V) (z : Z) :
    h.extendOp L z = ι (L (re z)) + Complex.I • ι (L (im z)) := rfl

theorem extendOp_ι (h : IsComplexification ι re im) (L : V →L[ℝ] V) (x : V) :
    h.extendOp L (ι x) = ι (L x) := by
  rw [extendOp_apply, h.re_ι, h.im_ι, map_zero, h.ι_zero, smul_zero, add_zero]

/-- A complex-linear operator that extends `L` is determined on all of `Z`. -/
theorem apply_eq_of_extends (h : IsComplexification ι re im) {L : V →L[ℝ] V} {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) (z : Z) :
    LC z = ι (L (re z)) + Complex.I • ι (L (im z)) := by
  conv_lhs => rw [← h.decomp z]
  rw [map_add, map_smul, hLC, hLC]

theorem re_apply_of_extends (h : IsComplexification ι re im) {L : V →L[ℝ] V} {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) (z : Z) : re (LC z) = L (re z) := by
  rw [h.apply_eq_of_extends hLC, h.re_apply]

theorem im_apply_of_extends (h : IsComplexification ι re im) {L : V →L[ℝ] V} {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) (z : Z) : im (LC z) = L (im z) := by
  rw [h.apply_eq_of_extends hLC, h.im_apply]

theorem re_pow_of_extends (h : IsComplexification ι re im) {L : V →L[ℝ] V} {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) (n : ℕ) (z : Z) : re ((LC ^ n) z) = (L ^ n) (re z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [clm_pow_succ_apply, h.re_apply_of_extends hLC, ih, clm_pow_succ_apply]

theorem im_pow_of_extends (h : IsComplexification ι re im) {L : V →L[ℝ] V} {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) (n : ℕ) (z : Z) : im ((LC ^ n) z) = (L ^ n) (im z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [clm_pow_succ_apply, h.im_apply_of_extends hLC, ih, clm_pow_succ_apply]

end IsComplexification

/-- **The splitting data pass to the complexification.**  If `L` on the real space `V` has the
splitting data and `LC` is a complex-linear bounded operator on a complexification `Z` of `V`
with `LC ∘ ι = ι ∘ L`, then `LC` has the splitting data with the same `μ`, `δ`, `ρ`. -/
theorem SplitData.complexify {ι : V → Z} {re im : Z → V} (hc : IsComplexification ι re im)
    {L : V →L[ℝ] V} {E φ : V →L[ℝ] ℝ} {v : V} {μ δ ρ C : ℝ} (h : SplitData L E φ v μ δ ρ C)
    {LC : Z →L[ℂ] Z} (hLC : ∀ x, LC (ι x) = ι (L x)) :
    ∃ C' : ℝ, SplitData LC (hc.extendFunctional E) (hc.extendFunctional φ) (ι v)
      (μ : ℂ) (δ : ℂ) ρ C' := by
  obtain ⟨cι, hcι⟩ := hc.ι_bound
  obtain ⟨cr, hcr⟩ := hc.re_bound
  obtain ⟨ci, hci⟩ := hc.im_bound
  obtain ⟨u₁, hu₁⟩ := h.E_surj
  have hcι0 : 0 ≤ max cι 0 := le_max_right _ _
  have hcι' : ∀ x, ‖ι x‖ ≤ max cι 0 * ‖x‖ := fun x =>
    (hcι x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max cι 0 * (max C 0 * (max cr 0 + max ci 0)),
    { eigen := by rw [hLC, h.eigen, hc.ι_smul]
      E_comp := fun z => by
        rw [hc.extendFunctional_apply, hc.extendFunctional_apply, hc.re_apply_of_extends hLC,
          hc.im_apply_of_extends hLC, h.E_comp, h.E_comp]
        push_cast
        ring
      phi_comp := fun z => by
        rw [hc.extendFunctional_apply, hc.extendFunctional_apply, hc.re_apply_of_extends hLC,
          hc.im_apply_of_extends hLC, h.phi_comp, h.phi_comp]
        push_cast
        ring
      E_v := by rw [hc.extendFunctional_apply, hc.re_ι, hc.im_ι, h.E_v]; simp
      phi_v := by rw [hc.extendFunctional_apply, hc.re_ι, hc.im_ι, h.phi_v]; simp
      E_surj := ⟨ι u₁, by rw [hc.extendFunctional_apply, hc.re_ι, hc.im_ι, hu₁]; simp⟩
      ne := fun heq => h.ne (Complex.ofReal_injective heq)
      rho_nonneg := h.rho_nonneg
      rho_lt_delta := by rw [Complex.norm_real]; exact h.rho_lt_delta
      rho_lt_mu := by rw [Complex.norm_real]; exact h.rho_lt_mu
      decay := ?_ }⟩
  intro z hE hφ n
  obtain ⟨hE1, hE2⟩ := (hc.extendFunctional_eq_zero E z).mp hE
  obtain ⟨hφ1, hφ2⟩ := (hc.extendFunctional_eq_zero φ z).mp hφ
  have hρn : 0 ≤ ρ ^ n := pow_nonneg h.rho_nonneg n
  have d1 : ‖(L ^ n) (re z)‖ ≤ max C 0 * ρ ^ n * (max cr 0 * ‖z‖) := by
    refine (h.decay (re z) hE1 hφ1 n).trans ?_
    have a1 : C * ρ ^ n ≤ max C 0 * ρ ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hρn
    have a2 : ‖re z‖ ≤ max cr 0 * ‖z‖ :=
      (hcr z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact mul_le_mul a1 a2 (norm_nonneg _) (mul_nonneg hC0 hρn)
  have d2 : ‖(L ^ n) (im z)‖ ≤ max C 0 * ρ ^ n * (max ci 0 * ‖z‖) := by
    refine (h.decay (im z) hE2 hφ2 n).trans ?_
    have a1 : C * ρ ^ n ≤ max C 0 * ρ ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hρn
    have a2 : ‖im z‖ ≤ max ci 0 * ‖z‖ :=
      (hci z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact mul_le_mul a1 a2 (norm_nonneg _) (mul_nonneg hC0 hρn)
  have e : (LC ^ n) z = ι ((L ^ n) (re z)) + Complex.I • ι ((L ^ n) (im z)) := by
    rw [← hc.re_pow_of_extends hLC, ← hc.im_pow_of_extends hLC, hc.decomp]
  rw [e]
  have t1 : ‖ι ((L ^ n) (re z))‖ ≤ max cι 0 * (max C 0 * ρ ^ n * (max cr 0 * ‖z‖)) :=
    (hcι' _).trans (mul_le_mul_of_nonneg_left d1 hcι0)
  have t2 : ‖Complex.I • ι ((L ^ n) (im z))‖ ≤ max cι 0 * (max C 0 * ρ ^ n * (max ci 0 * ‖z‖)) := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (hcι' _).trans (mul_le_mul_of_nonneg_left d2 hcι0)
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

/-- **The spectrum of the complexification.**  For every complexification `Z` of `V` and every
complex-linear bounded `LC` extending `L`:
`spectrum ℂ LC ⊆ {μ, δ} ∪ closedBall 0 ρ`, and `μ`, `δ` are in the spectrum. -/
theorem SplitData.spectrum_complexification [CompleteSpace Z] {ι : V → Z} {re im : Z → V}
    (hc : IsComplexification ι re im) {L : V →L[ℝ] V} {E φ : V →L[ℝ] ℝ} {v : V}
    {μ δ ρ C : ℝ} (h : SplitData L E φ v μ δ ρ C) {LC : Z →L[ℂ] Z}
    (hLC : ∀ x, LC (ι x) = ι (L x)) :
    spectrum ℂ LC ⊆ {(μ : ℂ), (δ : ℂ)} ∪ Metric.closedBall (0 : ℂ) ρ ∧
      (μ : ℂ) ∈ spectrum ℂ LC ∧ (δ : ℂ) ∈ spectrum ℂ LC := by
  obtain ⟨C', h'⟩ := h.complexify hc hLC
  exact ⟨h'.spectrum_subset, h'.mu_mem_spectrum, h'.delta_mem_spectrum⟩

end Complexification

end Feigenbaum
