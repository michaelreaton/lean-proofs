module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-!
# Finite-horizon ODE existence tools

This module packages the Picard--Lindelöf statement used by the trapping-region
argument.  In a complete real normed space, a globally bounded,
globally Lipschitz autonomous vector field has a solution from every initial
point on `[0, T]` for every `T ≥ 0`.  In finite dimensions a `C¹` compactly
supported field supplies both hypotheses.
-/

namespace SelkovRunaway.OdeFiniteHorizon

open Metric Set Filter
open scoped NNReal

/-- In a complete real normed space, a globally bounded, globally Lipschitz
autonomous vector field has a solution from every initial point on every
interval `[0, T]`, `T ≥ 0`. -/
theorem exists_solution_Icc_of_bounded_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (K L : ℝ≥0)
    (hL : ∀ x, ‖f x‖ ≤ L) (hK : LipschitzWith K f)
    (x₀ : E) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt x (f (x t)) (Icc (0 : ℝ) T) t := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let a : ℝ≥0 := ⟨(L : ℝ) * T, mul_nonneg L.coe_nonneg hT⟩
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ f) t₀ x₀ a 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro x _hx
      exact hL x
    · exact hK.lipschitzOnWith
    · simp only [t₀, sub_zero, max_eq_left hT, NNReal.coe_zero]
      exact le_rfl
  simpa [t₀] using hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A compactly supported `C¹` autonomous vector field on a finite-dimensional
complete real normed space has a solution from every initial point on every
interval `[0, T]`, `T ≥ 0`. -/
theorem exists_solution_Icc_of_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {f : E → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x₀ : E) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt x (f (x t)) (Icc (0 : ℝ) T) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  exact exists_solution_Icc_of_bounded_lipschitz K L
    (fun x ↦ (hC x).trans (le_max_left C 0)) hK x₀ T hT

/-- Two closed-interval solutions of the same autonomous `C¹` vector field
with the same initial value agree.  Only the compact union of the two traces
needs one Lipschitz constant, so no global Lipschitz assumption is required. -/
theorem eqOn_Icc_of_contDiff_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ 1 f)
    {y z : ℝ → E} {T : ℝ}
    (hy₀ : y 0 = z 0)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt y (f (y t)) (Icc (0 : ℝ) T) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt z (f (z t)) (Icc (0 : ℝ) T) t) :
    Set.EqOn y z (Icc (0 : ℝ) T) := by
  have hyc : ContinuousOn y (Icc (0 : ℝ) T) :=
    HasDerivWithinAt.continuousOn hy
  have hzc : ContinuousOn z (Icc (0 : ℝ) T) :=
    HasDerivWithinAt.continuousOn hz
  let trace : Set E := y '' Icc (0 : ℝ) T ∪ z '' Icc (0 : ℝ) T
  have htrace : IsCompact trace := by
    exact (isCompact_Icc.image_of_continuousOn hyc).union
      (isCompact_Icc.image_of_continuousOn hzc)
  obtain ⟨K, hK⟩ :=
    hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact htrace
  apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ : ℝ ↦ f) (s := fun _ : ℝ ↦ trace) (K := K)
      (f := y) (g := z) (a := 0) (b := T)
  · intro _ _
    exact hK
  · exact hyc
  · intro t ht
    have hrestricted := (hy t ⟨ht.1, ht.2.le⟩).mono (by
      intro u hu
      exact ⟨le_trans ht.1 hu.1, hu.2⟩ : Icc t T ⊆ Icc 0 T)
    have hset : Icc t T = Iic T ∩ Ici t := by
      ext u
      simp [and_comm]
    rw [hset] at hrestricted
    have heq : (Iic T ∩ Ici t : Set ℝ) =ᶠ[nhds t] (Ici t : Set ℝ) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Iic_mem_nhds ht.2] with u hu
      simp [hu]
    exact hrestricted.congr_set heq
  · intro t ht
    exact Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · exact hzc
  · intro t ht
    have hrestricted := (hz t ⟨ht.1, ht.2.le⟩).mono (by
      intro u hu
      exact ⟨le_trans ht.1 hu.1, hu.2⟩ : Icc t T ⊆ Icc 0 T)
    have hset : Icc t T = Iic T ∩ Ici t := by
      ext u
      simp [and_comm]
    rw [hset] at hrestricted
    have heq : (Iic T ∩ Ici t : Set ℝ) =ᶠ[nhds t] (Ici t : Set ℝ) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Iic_mem_nhds ht.2] with u hu
      simp [hu]
    exact hrestricted.congr_set heq
  · intro t ht
    exact Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · exact hy₀

end SelkovRunaway.OdeFiniteHorizon
