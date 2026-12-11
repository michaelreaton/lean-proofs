module

public import SelkovRunaway.OdeFiniteHorizon
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Trapping regions for autonomous ODEs

Generic tools for proving that an autonomous `C¹` vector field has a solution
on all of `[0, ∞)` when an a priori estimate is available:

* scalar comparison lemmas for functions with a derivative on `[a, t]`;
* `exists_solution_Icc_of_trap`: for a `C¹` autonomous field on a
  finite-dimensional complete real normed space, `T ≥ 0`, and a closed bounded
  set `K` containing the initial value `z₀`: if for every `t ∈ [0, T]` each
  exact solution from `z₀` that stays in `K` on `[0, t]` is, at time `t`, in
  the *interior* of `K`, then an exact solution from `z₀` exists on `[0, T]`
  and stays in `K`.  The proof solves a compactly supported cutoff of the field and shows
  by continuous induction that the cutoff never acts;
* `exists_solution_Ici_of_forall_Icc`: finite-horizon solutions of a `C¹` field
  glue to one solution on `[0, ∞)`, because they agree on overlaps.

Nothing here is specific to a particular model.
-/

noncomputable section

namespace SelkovRunaway.OdeTrappingRegion

open Metric Set Filter
open scoped Topology
open SelkovRunaway.OdeFiniteHorizon

/-! ### Scalar comparison lemmas -/

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative within `[a, b]` at a point `a ≤ s < b` is a derivative within
`[s, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → E} {f' : E} {a b s : ℝ}
    (hs : s ∈ Ico a b) (h : HasDerivWithinAt f f' (Icc a b) s) :
    HasDerivWithinAt f f' (Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))

/-- Comparison: if `f a ≤ g a` and `f' ≤ g'` on `[a, t]` then `f ≤ g` on
`[a, t]`. -/
theorem le_of_deriv_le_on_Icc {f f' g g' : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hg : ∀ s ∈ Icc a t, HasDerivWithinAt g (g' s) (Icc a t) s)
    (h₀ : f a ≤ g a) (hle : ∀ s ∈ Icc a t, f' s ≤ g' s) :
    ∀ s ∈ Icc a t, f s ≤ g s := by
  intro s hs
  exact image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f')
    (fun u hu ↦ (hf u hu).continuousWithinAt)
    (fun u hu ↦ hasDerivWithinAt_Ici_of_Icc hu (hf u ⟨hu.1, hu.2.le⟩))
    (B := g) (B' := g') h₀
    (fun u hu ↦ (hg u hu).continuousWithinAt)
    (fun u hu ↦ hasDerivWithinAt_Ici_of_Icc hu (hg u ⟨hu.1, hu.2.le⟩))
    (fun u hu ↦ hle u ⟨hu.1, hu.2.le⟩) hs

/-- A function with nonnegative derivative on `[a, t]` does not go below its
initial value. -/
theorem initial_le_of_deriv_nonneg_on_Icc {f f' : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hnonneg : ∀ s ∈ Icc a t, 0 ≤ f' s) :
    ∀ s ∈ Icc a t, f a ≤ f s :=
  le_of_deriv_le_on_Icc (f := fun _ ↦ f a) (f' := fun _ ↦ 0)
    (fun s _ ↦ hasDerivWithinAt_const s (Icc a t) (f a)) hf le_rfl hnonneg

/-- A function with nonpositive derivative on `[a, t]` does not go above its
initial value. -/
theorem le_initial_of_deriv_nonpos_on_Icc {f f' : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hnonpos : ∀ s ∈ Icc a t, f' s ≤ 0) :
    ∀ s ∈ Icc a t, f s ≤ f a :=
  le_of_deriv_le_on_Icc (g := fun _ ↦ f a) (g' := fun _ ↦ 0)
    hf (fun s _ ↦ hasDerivWithinAt_const s (Icc a t) (f a)) le_rfl hnonpos

/-- A function with zero derivative on `[a, t]` is constant there. -/
theorem eq_initial_of_deriv_eq_zero_on_Icc {f f' : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hzero : ∀ s ∈ Icc a t, f' s = 0) :
    ∀ s ∈ Icc a t, f s = f a := by
  intro s hs
  exact le_antisymm
    (le_initial_of_deriv_nonpos_on_Icc hf (fun u hu ↦ (hzero u hu).le) s hs)
    (initial_le_of_deriv_nonneg_on_Icc hf (fun u hu ↦ (hzero u hu).ge) s hs)

/-- Exponential lower bound: let `t ≥ 0` and let `f` have derivative `f'`
within `[0, t]` with `f' ≥ -M f` there.  Then `f t ≥ f 0 · exp (-M t)`.  In particular a positive initial value stays
positive. -/
theorem exp_lower_bound_on_Icc {f f' : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) t) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, -(M * f s) ≤ f' s) :
    f 0 * Real.exp (-(M * t)) ≤ f t := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (M * u))
      (Real.exp (M * s) * M) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul M).exp
  have hg : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u ↦ f u * Real.exp (M * u))
        (f' s * Real.exp (M * s) + f s * (Real.exp (M * s) * M))
        (Icc (0 : ℝ) t) s := by
    intro s hs
    exact (hf s hs).mul (hexp s).hasDerivWithinAt
  have hmono := initial_le_of_deriv_nonneg_on_Icc hg (by
    intro s hs
    have h1 := hM s hs
    have h2 := Real.exp_pos (M * s)
    nlinarith) t (right_mem_Icc.mpr ht)
  simp only [mul_zero, Real.exp_zero, mul_one] at hmono
  have hprod : Real.exp (M * t) * Real.exp (-(M * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc f 0 * Real.exp (-(M * t))
      ≤ f t * Real.exp (M * t) * Real.exp (-(M * t)) :=
        mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
    _ = f t := by rw [mul_assoc, hprod, mul_one]

/-- Under the hypotheses of `exp_lower_bound_on_Icc`, if `f 0 > 0` then
`f t > 0`. -/
theorem pos_of_deriv_ge_neg_mul_on_Icc {f f' : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) t) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, -(M * f s) ≤ f' s) (h₀ : 0 < f 0) :
    0 < f t :=
  lt_of_lt_of_le (mul_pos h₀ (Real.exp_pos _)) (exp_lower_bound_on_Icc ht hf hM)

end Scalar

/-! ### Cutoff fields and the trapping principle -/

section Trap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [HasContDiffBump E]

/-- A smooth bump equal to one on the closed ball of radius `R`. -/
def cutoffBump (E : Type*) [NormedAddCommGroup E] (R : ℝ) (hR : 0 < R) :
    ContDiffBump (0 : E) where
  rIn := R
  rOut := R + 1
  rIn_pos := hR
  rIn_lt_rOut := by linarith

/-- The vector field multiplied by the bump: it agrees with `f` on the closed
ball of radius `R` and vanishes outside the open ball of radius `R + 1`; in
finite dimensions it is compactly supported. -/
def cutoffField (f : E → E) (R : ℝ) (hR : 0 < R) (y : E) : E :=
  cutoffBump E R hR y • f y

theorem cutoffField_eq_of_mem_closedBall (f : E → E) {R : ℝ} (hR : 0 < R)
    {y : E} (hy : y ∈ closedBall (0 : E) R) :
    cutoffField f R hR y = f y := by
  simp [cutoffField, (cutoffBump E R hR).one_of_mem_closedBall hy]

theorem exists_cutoff_solution [CompleteSpace E] [FiniteDimensional ℝ E]
    {f : E → E}
    (hf : ContDiff ℝ 1 f) (z₀ : E) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    ∃ z : ℝ → E, z 0 = z₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt z (cutoffField f R hR (z t)) (Icc (0 : ℝ) T) t := by
  have hb : ContDiff ℝ 1 (fun y : E ↦ cutoffBump E R hR y) :=
    (ContDiffBump.contDiff (n := ⊤) (cutoffBump E R hR)).of_le (by norm_num)
  exact exists_solution_Icc_of_contDiff_hasCompactSupport
    (hb.smul hf) ((cutoffBump E R hR).hasCompactSupport.smul_right) z₀ T hT

/-- **Trapping principle.**  Let `f` be a `C¹` autonomous field on a
finite-dimensional complete real normed space, let `T ≥ 0`, and let `K` be a
closed subset of the closed ball of radius `R > 0`, containing the initial
value `z₀`.  Suppose that whenever an exact solution starting at `z₀` has
stayed in `K` on `[0, t]`, `0 ≤ t ≤ T`, the set `K` is a neighbourhood of its
position at time `t`.  Then an exact solution exists on `[0, T]` and
stays in `K`. -/
theorem exists_solution_Icc_of_trap [CompleteSpace E] [FiniteDimensional ℝ E]
    {f : E → E}
    (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsClosed K)
    {R : ℝ} (hR : 0 < R) (hKR : K ⊆ closedBall (0 : E) R)
    {z₀ : E} (h₀ : z₀ ∈ K) {T : ℝ} (hT : 0 ≤ T)
    (hstep : ∀ z : ℝ → E, z 0 = z₀ → ∀ t ∈ Icc (0 : ℝ) T,
      (∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt z (f (z s)) (Icc (0 : ℝ) t) s) →
      (∀ s ∈ Icc (0 : ℝ) t, z s ∈ K) → K ∈ 𝓝 (z t)) :
    ∃ z : ℝ → E, z 0 = z₀ ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt z (f (z s)) (Icc (0 : ℝ) T) s) ∧
      ∀ s ∈ Icc (0 : ℝ) T, z s ∈ K := by
  obtain ⟨z, hz₀, hz⟩ := exists_cutoff_solution hf z₀ hR hT
  have hcont : ContinuousOn z (Icc (0 : ℝ) T) :=
    fun u hu ↦ (hz u hu).continuousWithinAt
  let safe : Set ℝ := {u | z u ∈ K}
  have hclosed : IsClosed (safe ∩ Icc (0 : ℝ) T) := by
    have h : IsClosed (Icc (0 : ℝ) T ∩ z ⁻¹' K) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc hK
    rw [inter_comm]
    exact h
  have hzero : (0 : ℝ) ∈ safe := by
    change z 0 ∈ K
    rw [hz₀]
    exact h₀
  have hall : Icc (0 : ℝ) T ⊆ safe := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hzero
    intro t ht hprefix
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have hexact : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt z (f (z s)) (Icc (0 : ℝ) t) s := by
      intro s hs
      have h1 := (hz s ⟨hs.1, hs.2.trans ht.2.le⟩).mono
        (Icc_subset_Icc_right ht.2.le)
      rwa [cutoffField_eq_of_mem_closedBall f hR (hKR (hprefix hs))] at h1
    have hnhds : K ∈ 𝓝 (z t) :=
      hstep z hz₀ t htT hexact (fun s hs ↦ hprefix hs)
    have hpre : z ⁻¹' K ∈ 𝓝[Icc (0 : ℝ) T] t :=
      (hz t htT).continuousWithinAt hnhds
    change z ⁻¹' K ∈ 𝓝[Ioi t] t
    rw [mem_nhdsWithin_iff_eventually] at hpre ⊢
    filter_upwards [hpre, Iic_mem_nhds ht.2] with u hu huT hut
    exact hu ⟨le_trans ht.1 (le_of_lt hut), huT⟩
  refine ⟨z, hz₀, ?_, fun s hs ↦ hall hs⟩
  intro s hs
  have h1 := hz s hs
  rwa [cutoffField_eq_of_mem_closedBall f hR (hKR (hall hs))] at h1

end Trap

/-! ### Gluing finite horizons -/

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solutions of a `C¹` autonomous field on `[0, ∞)` with the same initial
value agree. -/
theorem eqOn_Ici_of_contDiff_one {f : E → E} (hf : ContDiff ℝ 1 f)
    {y z : ℝ → E} (h₀ : y 0 = z 0)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (f (y t)) (Ici (0 : ℝ)) t)
    (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (f (z t)) (Ici (0 : ℝ)) t) :
    EqOn y z (Ici (0 : ℝ)) := by
  intro t ht
  exact eqOn_Icc_of_contDiff_one hf h₀
    (fun s hs ↦ (hy s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz s hs.1).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

/-- If a `C¹` autonomous field has a solution with initial value `z₀` on every
finite horizon `[0, T]`, it has one on `[0, ∞)`. -/
theorem exists_solution_Ici_of_forall_Icc {f : E → E} (hf : ContDiff ℝ 1 f)
    (z₀ : E)
    (h : ∀ T : ℝ, 0 ≤ T → ∃ z : ℝ → E, z 0 = z₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (f (z t)) (Icc (0 : ℝ) T) t) :
    ∃ z : ℝ → E, z 0 = z₀ ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (f (z t)) (Ici (0 : ℝ)) t := by
  choose seg hseg₀ hseg using h
  have overlap : ∀ (T U : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U), T ≤ U →
      EqOn (seg T hT) (seg U hU) (Icc (0 : ℝ) T) := by
    intro T U hT hU hTU
    apply eqOn_Icc_of_contDiff_one hf
    · rw [hseg₀, hseg₀]
    · exact hseg T hT
    · intro t ht
      exact (hseg U hU t ⟨ht.1, ht.2.trans hTU⟩).mono
        (Icc_subset_Icc_right hTU)
  let z : ℝ → E := fun t ↦
    if ht : 0 ≤ t then seg (t + 1) (by linarith) t else z₀
  have hzseg : ∀ (T : ℝ) (hT : 0 ≤ T), EqOn z (seg T hT) (Icc (0 : ℝ) T) := by
    intro T hT t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
    have hzt : z t = seg (t + 1) ht1 t := by
      simp only [z, ht0, dite_true]
    rw [hzt]
    rcases le_total (t + 1) T with hle | hle
    · exact overlap (t + 1) T ht1 hT hle ⟨ht0, by linarith⟩
    · exact (overlap T (t + 1) hT ht1 hle ht).symm
  refine ⟨z, ?_, ?_⟩
  · have h0 := hzseg 0 le_rfl (left_mem_Icc.mpr le_rfl)
    rw [h0, hseg₀]
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have hT : (0 : ℝ) ≤ t + 1 := by linarith
    have htT : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht0, by linarith⟩
    have heq := hzseg (t + 1) hT
    have hlocal : HasDerivWithinAt z (f (z t)) (Icc (0 : ℝ) (t + 1)) t := by
      have hs := hseg (t + 1) hT t htT
      rw [← heq htT] at hs
      exact hs.congr (fun u hu ↦ heq hu) (heq htT)
    refine hlocal.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iic (t + 1), Iic_mem_nhds (by linarith), fun u hu ↦ ⟨hu.2, hu.1⟩⟩

end Glue

end SelkovRunaway.OdeTrappingRegion
