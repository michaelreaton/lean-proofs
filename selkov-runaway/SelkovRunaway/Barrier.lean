module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace SelkovRunaway.Barrier

open Set Filter
open scoped Topology

/-- Interval-shifted lower barrier. -/
theorem lower_bound_of_hasDerivWithinAt_pos_below_on_Icc
    (f f' : ℝ → ℝ) (threshold a t : ℝ)
    (hat : a ≤ t)
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hpos : ∀ s ∈ Icc a t, f s ≤ threshold → 0 < f' s) :
    min (f a) threshold ≤ f t := by
  by_contra hbad
  have hbad' : f t < min (f a) threshold := lt_of_not_ge hbad
  have hcont : ContinuousOn f (Icc a t) := by
    intro s hs
    exact (hf s hs).continuousWithinAt
  obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hat) hcont
  have hct : f c ≤ f t := hcmin (right_mem_Icc.mpr hat)
  have hca : c ≠ a := by
    intro h
    rw [h] at hct
    exact (not_lt_of_ge hct) (hbad'.trans_le (min_le_left _ _))
  have hcgt : a < c := lt_of_le_of_ne hc.1 hca.symm
  have hcthreshold : f c ≤ threshold := by
    exact hct.trans (le_of_lt (hbad'.trans_le (min_le_right _ _)))
  have hderivPos : 0 < f' c := hpos c hc hcthreshold
  have hsegment : segment ℝ c a ⊆ Icc a t :=
    (convex_Icc a t).segment_subset hc (left_mem_Icc.mpr hat)
  have htangent : a - c ∈ posTangentConeAt (Icc a t) c :=
    sub_mem_posTangentConeAt_of_segment_subset hsegment
  have hlocal : IsLocalMinOn f (Icc a t) c := hcmin.localize
  have hnonneg := hlocal.hasFDerivWithinAt_nonneg
    (hf c hc).hasFDerivWithinAt htangent
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonneg
  nlinarith [hcgt, hderivPos]

/-- Interval-shifted upper barrier. -/
theorem upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
    (f f' : ℝ → ℝ) (threshold a t : ℝ)
    (hat : a ≤ t)
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hneg : ∀ s ∈ Icc a t, threshold ≤ f s → f' s < 0) :
    f t ≤ max (f a) threshold := by
  have hlower : min (-f a) (-threshold) ≤ -f t :=
    lower_bound_of_hasDerivWithinAt_pos_below_on_Icc
      (fun u ↦ -f u) (fun s ↦ -f' s) (-threshold) a t hat
      (fun s hs ↦ (hf s hs).neg)
      (fun s hs hbelow ↦ by
        have habove : threshold ≤ f s := by linarith
        linarith [hneg s hs habove])
  have hidentity : min (-f a) (-threshold) = -max (f a) threshold := by
    rcases le_total (f a) threshold with h | h
    · rw [max_eq_right h, min_eq_right]
      linarith
    · rw [max_eq_left h, min_eq_left]
      linarith
  rw [hidentity] at hlower
  linarith

/-- Nonsmooth upper barrier for a continuous envelope `V` on `[a, t]`, for
instance a finite minimum of branches.  At each `x ∈ [a, t)` the selected
branch agrees with `V` at `x` and is at least `V` everywhere.  If the selected
branch is differentiable within the interval at `x`, with negative derivative
whenever `V x` is at or above the threshold, then `V ≤ max (V a) threshold` on
`[a, t]`.  The selector may be discontinuous: the proof never differentiates
it or the envelope, only the selected branch, whose right slope gives the
contradiction. -/
theorem upper_bound_of_active_minorant_hasDerivWithinAt_neg_above_on_Icc
    {ι : Type*}
    (V : ℝ → ℝ) (f f' : ι → ℝ → ℝ) (pick : ℝ → ι)
    (threshold a t : ℝ)
    (hVcont : ContinuousOn V (Icc a t))
    (hactive : ∀ x ∈ Ico a t, V x = f (pick x) x)
    (hminor : ∀ x ∈ Ico a t, ∀ z, V z ≤ f (pick x) z)
    (hderiv : ∀ x ∈ Ico a t,
      HasDerivWithinAt (f (pick x)) (f' (pick x) x) (Icc a t) x)
    (hneg : ∀ x ∈ Ico a t, threshold ≤ V x → f' (pick x) x < 0) :
    ∀ x ∈ Icc a t, V x ≤ max (V a) threshold := by
  let M := max (V a) threshold
  let d : ℝ → ℝ := fun x ↦ f' (pick x) x
  have hslope : ∀ x ∈ Ico a t, ∀ r, d x < r →
      ∃ᶠ z in 𝓝[>] x, slope V x z < r := by
    intro x hx r hr
    have hright : HasDerivWithinAt (f (pick x)) (d x) (Ici x) x :=
      (hderiv x hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    have hfreq := hright.liminf_right_slope_le hr
    refine (hfreq.and_eventually self_mem_nhdsWithin).mono ?_
    intro z hz
    have hzpos : 0 < z - x := sub_pos.mpr hz.2
    have hle : slope V x z ≤ slope (f (pick x)) x z := by
      rw [slope_def_field, slope_def_field, hactive x hx]
      exact (div_le_div_iff_of_pos_right hzpos).2
        (sub_le_sub_right (hminor x hx z) (f (pick x) x))
    exact hle.trans_lt hz.1
  apply image_le_of_liminf_slope_right_lt_deriv_boundary' hVcont hslope
  · exact le_max_left _ _
  · exact continuousOn_const
  · intro x _
    exact hasDerivWithinAt_const x (Ici x) M
  · intro x hx hVM
    have hthreshold : threshold ≤ V x := by
      rw [hVM]
      exact le_max_right _ _
    exact hneg x hx hthreshold

/-- Nonsmooth two-branch upper barrier.  It never differentiates `max`:
at a maximum of the envelope, one active differentiable branch is itself
maximal and supplies the derivative contradiction. -/
theorem upper_bound_of_active_hasDerivWithinAt_neg_above_max_on_Icc
    (f g f' g' : ℝ → ℝ) (threshold a t : ℝ)
    (hat : a ≤ t)
    (hf : ∀ s ∈ Icc a t, HasDerivWithinAt f (f' s) (Icc a t) s)
    (hg : ∀ s ∈ Icc a t, HasDerivWithinAt g (g' s) (Icc a t) s)
    (hfNeg : ∀ s ∈ Icc a t,
      threshold ≤ max (f s) (g s) → g s ≤ f s → f' s < 0)
    (hgNeg : ∀ s ∈ Icc a t,
      threshold ≤ max (f s) (g s) → f s ≤ g s → g' s < 0) :
    max (f t) (g t) ≤ max (max (f a) (g a)) threshold := by
  by_contra hbad
  have hbad' : max (max (f a) (g a)) threshold < max (f t) (g t) :=
    lt_of_not_ge hbad
  have hcont : ContinuousOn (fun s ↦ max (f s) (g s)) (Icc a t) :=
    fun s hs ↦ (hf s hs).continuousWithinAt.max
      (hg s hs).continuousWithinAt
  obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hat) hcont
  have hct : max (f t) (g t) ≤ max (f c) (g c) :=
    hcmax (right_mem_Icc.mpr hat)
  have hca : c ≠ a := by
    intro h
    rw [h] at hct
    have hinit : max (f a) (g a) ≤
        max (max (f a) (g a)) threshold := le_max_left _ _
    linarith
  have hcgt : a < c := lt_of_le_of_ne hc.1 hca.symm
  have hthreshold : threshold ≤ max (f c) (g c) := by
    have hle := le_max_right (max (f a) (g a)) threshold
    linarith
  have hsegment : segment ℝ c a ⊆ Icc a t :=
    (convex_Icc a t).segment_subset hc (left_mem_Icc.mpr hat)
  have htangent : a - c ∈ posTangentConeAt (Icc a t) c :=
    sub_mem_posTangentConeAt_of_segment_subset hsegment
  rcases le_total (g c) (f c) with hgf | hfg
  · have hfmax : IsMaxOn f (Icc a t) c := by
      intro y hy
      have hyEnvelope := hcmax hy
      change max (f y) (g y) ≤ max (f c) (g c) at hyEnvelope
      change f y ≤ f c
      rw [max_eq_left hgf] at hyEnvelope
      exact (le_max_left (f y) (g y)).trans hyEnvelope
    have hnonpos := hfmax.localize.hasFDerivWithinAt_nonpos
      (hf c hc).hasFDerivWithinAt htangent
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonpos
    nlinarith [hfNeg c hc hthreshold hgf]
  · have hgmax : IsMaxOn g (Icc a t) c := by
      intro y hy
      have hyEnvelope := hcmax hy
      change max (f y) (g y) ≤ max (f c) (g c) at hyEnvelope
      change g y ≤ g c
      rw [max_eq_right hfg] at hyEnvelope
      exact (le_max_right (f y) (g y)).trans hyEnvelope
    have hnonpos := hgmax.localize.hasFDerivWithinAt_nonpos
      (hg c hc).hasFDerivWithinAt htangent
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonpos
    nlinarith [hgNeg c hc hthreshold hfg]

/-- If a scalar trajectory on `[0, ∞)` has derivative below `-1` whenever it is
at or above a threshold, then from some time `T ≥ 0` on it is at or below that
threshold. -/
theorem eventually_le_of_hasDerivWithinAt_lt_neg_one_above
    (f f' : ℝ → ℝ) (threshold : ℝ)
    (hf : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt f (f' s) (Ici (0 : ℝ)) s)
    (hneg : ∀ s ∈ Ici (0 : ℝ), threshold ≤ f s → f' s < -1) :
    ∃ T ∈ Ici (0 : ℝ), ∀ t ∈ Ici T, f t ≤ threshold := by
  let T := max 0 (f 0 - threshold) + 1
  have hT0 : 0 ≤ T := by
    dsimp [T]
    linarith [le_max_left (0 : ℝ) (f 0 - threshold)]
  have hTgap : f 0 - threshold < T := by
    dsimp [T]
    linarith [le_max_right (0 : ℝ) (f 0 - threshold)]
  have hcross : ∃ s ∈ Icc (0 : ℝ) T, f s ≤ threshold := by
    by_contra hnone
    push Not at hnone
    have hcont : ContinuousOn f (Icc (0 : ℝ) T) := by
      intro s hs
      exact (hf s hs.1).continuousWithinAt.mono
        (fun u hu ↦ hu.1)
    have hfInterior : ∀ s ∈ interior (Icc (0 : ℝ) T),
        HasDerivWithinAt f (f' s) (interior (Icc (0 : ℝ) T)) s := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) T := interior_subset hs
      exact (hf s hsIcc.1).mono
        (fun u hu ↦ (interior_subset hu).1)
    have hdiff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) T)) :=
      fun s hs ↦ (hfInterior s hs).differentiableWithinAt
    have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) T), deriv f s ≤ -1 := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) T := interior_subset hs
      rw [deriv_eqOn isOpen_interior hfInterior hs]
      exact (hneg s hsIcc.1 (le_of_lt (hnone s hsIcc))).le
    have hdescent := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
      hcont hdiff hderiv 0 (left_mem_Icc.mpr hT0)
        T (right_mem_Icc.mpr hT0) hT0
    have hTabove := hnone T (right_mem_Icc.mpr hT0)
    nlinarith
  obtain ⟨s, hs, hsbelow⟩ := hcross
  refine ⟨T, hT0, ?_⟩
  intro t ht
  have hst : s ≤ t := hs.2.trans ht
  have hwithin : ∀ u ∈ Icc s t,
      HasDerivWithinAt f (f' u) (Icc s t) u := by
    intro u hu
    exact (hf u (hs.1.trans hu.1)).mono
      (fun v hv ↦ hs.1.trans hv.1)
  have hup := upper_bound_of_hasDerivWithinAt_neg_above_on_Icc
    f f' threshold s t hst hwithin
      (fun u hu habove ↦ (hneg u (hs.1.trans hu.1) habove).trans (by norm_num))
  simpa [max_eq_right hsbelow] using hup

/-- On a half-line `[start, ∞)`: if the derivative of a scalar trajectory is at
least a fixed positive gap whenever the trajectory is at or below a threshold,
then from some time on it is at or above that threshold.  The starting
time is arbitrary so sequential barrier ladders can reuse the receiver. -/
theorem eventually_ge_of_hasDerivWithinAt_ge_pos_below_on_Ici
    (f f' : ℝ → ℝ) (threshold gap start : ℝ) (hgap : 0 < gap)
    (hf : ∀ s ∈ Ici start,
      HasDerivWithinAt f (f' s) (Ici start) s)
    (hpos : ∀ s ∈ Ici start, f s ≤ threshold → gap ≤ f' s) :
    ∃ T ∈ Ici start, ∀ t ∈ Ici T, threshold ≤ f t := by
  let stop := start + max 0 ((threshold - f start) / gap) + 1
  have hstartStop : start ≤ stop := by
    dsimp [stop]
    linarith [le_max_left (0 : ℝ) ((threshold - f start) / gap)]
  have hgrowthGap : threshold - f start < gap * (stop - start) := by
    have hmax := le_max_right (0 : ℝ) ((threshold - f start) / gap)
    have hmul := mul_le_mul_of_nonneg_left hmax hgap.le
    have hdiv : gap * ((threshold - f start) / gap) = threshold - f start := by
      field_simp
    rw [hdiv] at hmul
    dsimp [stop]
    nlinarith
  have hcross : ∃ s ∈ Icc start stop, threshold ≤ f s := by
    by_contra hnone
    push Not at hnone
    have hcont : ContinuousOn f (Icc start stop) := by
      intro s hs
      exact (hf s hs.1).continuousWithinAt.mono (fun u hu ↦ hu.1)
    have hfInterior : ∀ s ∈ interior (Icc start stop),
        HasDerivWithinAt f (f' s) (interior (Icc start stop)) s := by
      intro s hs
      have hsIcc : s ∈ Icc start stop := interior_subset hs
      exact (hf s hsIcc.1).mono (fun u hu ↦ (interior_subset hu).1)
    have hdiff : DifferentiableOn ℝ f (interior (Icc start stop)) :=
      fun s hs ↦ (hfInterior s hs).differentiableWithinAt
    have hderiv : ∀ s ∈ interior (Icc start stop), gap ≤ deriv f s := by
      intro s hs
      have hsIcc : s ∈ Icc start stop := interior_subset hs
      rw [deriv_eqOn isOpen_interior hfInterior hs]
      exact hpos s hsIcc.1 (le_of_lt (hnone s hsIcc))
    have hgrowth := (convex_Icc start stop).mul_sub_le_image_sub_of_le_deriv
      hcont hdiff hderiv start (left_mem_Icc.mpr hstartStop)
        stop (right_mem_Icc.mpr hstartStop) hstartStop
    have hstopBelow := hnone stop (right_mem_Icc.mpr hstartStop)
    nlinarith
  obtain ⟨T, hTinterval, hTabove⟩ := hcross
  refine ⟨T, hTinterval.1, ?_⟩
  intro t ht
  have hTt : T ≤ t := ht
  have hwithin : ∀ u ∈ Icc T t,
      HasDerivWithinAt f (f' u) (Icc T t) u := by
    intro u hu
    exact (hf u (hTinterval.1.trans hu.1)).mono
      (fun v hv ↦ hTinterval.1.trans hv.1)
  have hlower := lower_bound_of_hasDerivWithinAt_pos_below_on_Icc
    f f' threshold T t hTt hwithin
      (fun u hu hbelow ↦ hgap.trans_le
        (hpos u (hTinterval.1.trans hu.1) hbelow))
  simpa [min_eq_right hTabove] using hlower

/-- If a scalar trajectory differentiable within `[0, T]`, `T ≥ 0`, ends below
its initial value, then at some time in `[0, T]` its value is at most the final
value and its derivative is nonpositive.  (The proof takes a minimizer on the
interval, which occurs at positive time.) -/
theorem exists_le_endpoint_with_deriv_nonpos_of_lt
    (f f' : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hfall : f T < f 0)
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s) :
    ∃ s ∈ Icc 0 T, f s ≤ f T ∧ f' s ≤ 0 := by
  have hcont : ContinuousOn f (Icc 0 T) := by
    intro s hs
    exact (hf s hs).continuousWithinAt
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT) hcont
  have hsT : f s ≤ f T := hsmin (right_mem_Icc.mpr hT)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsT
    exact (not_lt_of_ge hsT) hfall
  have hspos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
  have hsegment : segment ℝ s 0 ⊆ Icc 0 T :=
    (convex_Icc 0 T).segment_subset hs (left_mem_Icc.mpr hT)
  have htangent : (0 : ℝ) - s ∈ posTangentConeAt (Icc 0 T) s :=
    sub_mem_posTangentConeAt_of_segment_subset hsegment
  have hlocal : IsLocalMinOn f (Icc 0 T) s := hsmin.localize
  have hnonneg := hlocal.hasFDerivWithinAt_nonneg
    (hf s hs).hasFDerivWithinAt htangent
  simp only [ContinuousLinearMap.toSpanSingleton_apply, zero_sub, smul_eq_mul] at hnonneg
  refine ⟨s, hs, hsT, ?_⟩
  nlinarith

/--
If a differentiable scalar trajectory has strictly positive derivative whenever
it is at or below a threshold, then it cannot cross below the smaller of its
initial value and that threshold.  This is the reusable one-dimensional
receiver for the persistence barriers.
-/
theorem lower_bound_of_hasDerivWithinAt_pos_below
    (f f' : ℝ → ℝ) (threshold t : ℝ)
    (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s)
    (hpos : ∀ s ∈ Icc 0 t, f s ≤ threshold → 0 < f' s) :
    min (f 0) threshold ≤ f t := by
  by_contra hbad
  have hbad' : f t < min (f 0) threshold := lt_of_not_ge hbad
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro s hs
    exact (hf s hs).continuousWithinAt
  obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ht) hcont
  have hct : f c ≤ f t := hcmin (right_mem_Icc.mpr ht)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hct
    exact (not_lt_of_ge hct) (hbad'.trans_le (min_le_left _ _))
  have hcpos : 0 < c := lt_of_le_of_ne hc.1 hc0.symm
  have hcthreshold : f c ≤ threshold := by
    exact hct.trans (le_of_lt (hbad'.trans_le (min_le_right _ _)))
  have hderivPos : 0 < f' c := hpos c hc hcthreshold
  have hsegment : segment ℝ c 0 ⊆ Icc 0 t :=
    (convex_Icc 0 t).segment_subset hc (left_mem_Icc.mpr ht)
  have htangent : (0 : ℝ) - c ∈ posTangentConeAt (Icc 0 t) c :=
    sub_mem_posTangentConeAt_of_segment_subset hsegment
  have hlocal : IsLocalMinOn f (Icc 0 t) c := hcmin.localize
  have hnonneg := hlocal.hasFDerivWithinAt_nonneg
    (hf c hc).hasFDerivWithinAt htangent
  simp only [ContinuousLinearMap.toSpanSingleton_apply, zero_sub, smul_eq_mul] at hnonneg
  nlinarith [hcpos, hderivPos]

/-- Dual scalar receiver: if the derivative is strictly negative whenever the
trajectory is at or above a threshold, the endpoint cannot exceed the larger
of its initial value and that threshold. -/
theorem upper_bound_of_hasDerivWithinAt_neg_above
    (f f' : ℝ → ℝ) (threshold t : ℝ)
    (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s)
    (hneg : ∀ s ∈ Icc 0 t, threshold ≤ f s → f' s < 0) :
    f t ≤ max (f 0) threshold := by
  have hlower : min (-f 0) (-threshold) ≤ -f t :=
    lower_bound_of_hasDerivWithinAt_pos_below
      (fun u ↦ -f u) (fun s ↦ -f' s) (-threshold) t ht
      (fun s hs ↦ (hf s hs).neg)
      (fun s hs hbelow ↦ by
        have habove : threshold ≤ f s := by linarith
        linarith [hneg s hs habove])
  have hidentity : min (-f 0) (-threshold) = -max (f 0) threshold := by
    rcases le_total (f 0) threshold with h | h
    · rw [max_eq_right h, min_eq_right]
      linarith
    · rw [max_eq_left h, min_eq_left]
      linarith
  rw [hidentity] at hlower
  linarith

/-- Full-derivative wrapper for
`lower_bound_of_hasDerivWithinAt_pos_below`. -/
theorem lower_bound_of_deriv_pos_below
    (f f' : ℝ → ℝ) (threshold t : ℝ)
    (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Icc 0 t, f s ≤ threshold → 0 < f' s) :
    min (f 0) threshold ≤ f t := by
  exact lower_bound_of_hasDerivWithinAt_pos_below f f' threshold t ht
    (fun s hs ↦ (hf s hs).hasDerivWithinAt) hpos

/-- Forward-time form of `lower_bound_of_deriv_pos_below`. -/
theorem lower_bound_of_deriv_pos_below_of_nonneg
    (f f' : ℝ → ℝ) (threshold t : ℝ)
    (ht : 0 ≤ t)
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s)
    (hpos : ∀ s, 0 ≤ s → f s ≤ threshold → 0 < f' s) :
    min (f 0) threshold ≤ f t := by
  exact lower_bound_of_deriv_pos_below f f' threshold t ht
    (fun s hs ↦ hf s hs.1) (fun s hs ↦ hpos s hs.1)

end SelkovRunaway.Barrier
