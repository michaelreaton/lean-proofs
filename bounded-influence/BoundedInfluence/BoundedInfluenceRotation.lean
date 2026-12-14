import BoundedInfluence.BoundedInfluenceSection

/-!
# One real threshold for all time: the supremum construction for the rotation by `√2 − 1`

`α = √2 − 1`, `c = 1 − α`. The desired map at phase `θ` is `G` (long block) for `θ < c` and `F`
(short block) otherwise. `Xs θ = sup_m Xm m θ` is built from the past of the phase; it satisfies
`Xs θ = f(pred θ) (Xs (pred θ))` with `pred θ = fract (θ − α)`, it is monotone in `θ ∈ [0, 1)`,
and `Xs θ < Xs c` for every `θ ∈ [0, c)` (`Xs_lt_c`). The threshold is `Tstar = F (Xs c)`.
-/

namespace BoundedInfluence

open Filter Topology Aff

/-! ## The two return maps as real functions -/

theorem slope_pos (f : Aff) (h : f.ev qA < f.ev qB) : (0 : ℝ) < f.a := by
  have : (0 : ℚ) < f.a := by
    simp only [ev, qA, qB] at h
    nlinarith
  exact_mod_cast this

theorem Fr_strictMono : StrictMono Fr := by
  have := slope_pos _ cert_parts.2.2.2.2.2.1
  intro a b hab; unfold Fr eval; nlinarith

theorem Gr_strictMono : StrictMono Gr := by
  have := slope_pos _ cert_parts.2.2.2.2.2.2.2.2.1
  intro a b hab; unfold Gr eval; nlinarith

theorem Fr_continuous : Continuous Fr := by unfold Fr eval; fun_prop
theorem Gr_continuous : Continuous Gr := by unfold Gr eval; fun_prop

/-! ## The rotation -/

/-- The rotation number `α = √2 − 1`. -/
noncomputable def alpha : ℝ := Real.sqrt 2 - 1

theorem alpha_bounds : 0 < alpha ∧ alpha < 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold alpha; constructor <;> nlinarith

theorem alpha_sq : alpha ^ 2 = 1 - 2 * alpha := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold alpha; nlinarith

theorem alpha_irrational (a b : ℤ) (hb : b ≠ 0) : alpha ≠ a / b := by
  intro h
  have hs := (irrational_iff_ne_rational _).1 irrational_sqrt_two (a + b) b hb
  apply hs
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold alpha at h
  push_cast
  field_simp
  rw [eq_div_iff hb'] at h
  linarith

/-- Predecessor phase. -/
noncomputable def pred (θ : ℝ) : ℝ := Int.fract (θ - alpha)

theorem pred_of_ge {θ : ℝ} (h0 : alpha ≤ θ) (h1 : θ < 1) : pred θ = θ - alpha := by
  unfold pred; rw [Int.fract_eq_iff]
  exact ⟨by linarith, by linarith [alpha_bounds.1], 0, by simp⟩

theorem pred_of_lt {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < alpha) : pred θ = θ - alpha + 1 := by
  unfold pred; rw [Int.fract_eq_iff]
  exact ⟨by linarith [alpha_bounds.2], by linarith, -1, by simp⟩

theorem pred_fract (x : ℝ) : pred (Int.fract x) = Int.fract (x - alpha) := by
  unfold pred
  rw [← Int.self_sub_floor x,
    show x - ⌊x⌋ - alpha = (x - alpha) + ((-⌊x⌋ : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]

/-- Phase of block `k`. -/
noncomputable def phase (k : ℕ) : ℝ := Int.fract (k * alpha)

theorem pred_phase (k : ℕ) : pred (phase (k + 1)) = phase k := by
  unfold phase; rw [pred_fract]; push_cast; ring_nf

/-- The desired map at phase `θ`. -/
noncomputable def fmap (θ x : ℝ) : ℝ := if θ < 1 - alpha then Gr x else Fr x

theorem fmap_mono (θ : ℝ) : StrictMono (fmap θ) := by
  unfold fmap; split_ifs
  · exact Gr_strictMono
  · exact Fr_strictMono

theorem fmap_cont (θ : ℝ) : Continuous (fmap θ) := by
  unfold fmap; split_ifs
  · exact Gr_continuous
  · exact Fr_continuous

theorem fmap_mem {θ x : ℝ} (h1 : (qA : ℝ) ≤ x) (h2 : x ≤ qB) :
    (qA : ℝ) ≤ fmap θ x ∧ fmap θ x ≤ qB := by
  have hF := Fr_bounds h1 h2
  have hG := Gr_bounds h1 h2
  have : (qA : ℝ) < 2839 / 10000 := by norm_num [qA]
  have : (2837 / 10000 : ℝ) < qB := by norm_num [qB]
  unfold fmap; split_ifs <;> constructor <;> linarith

/-! ## The supremum -/

/-- Depth-`m` approximation from the bottom `qA` of `I`. -/
noncomputable def Xm : ℕ → ℝ → ℝ
  | 0, _ => qA
  | m + 1, θ => fmap (pred θ) (Xm m (pred θ))

theorem Xm_mem : ∀ (m : ℕ) (θ : ℝ), (qA : ℝ) ≤ Xm m θ ∧ Xm m θ ≤ qB
  | 0, _ => ⟨le_rfl, show (qA : ℝ) ≤ qB by norm_num [qA, qB]⟩
  | m + 1, θ => fmap_mem (Xm_mem m (pred θ)).1 (Xm_mem m (pred θ)).2

theorem Xm_succ_le : ∀ (m : ℕ) (θ : ℝ), Xm m θ ≤ Xm (m + 1) θ
  | 0, θ => (Xm_mem 1 θ).1
  | m + 1, θ => (fmap_mono (pred θ)).monotone (Xm_succ_le m (pred θ))

theorem Xm_mono_m (θ : ℝ) : Monotone (fun m => Xm m θ) :=
  monotone_nat_of_le_succ (fun m => Xm_succ_le m θ)

theorem Xm_bdd (θ : ℝ) : BddAbove (Set.range (fun m => Xm m θ)) :=
  ⟨qB, by rintro _ ⟨m, rfl⟩; exact (Xm_mem m θ).2⟩

/-- The section point attached to phase `θ`. -/
noncomputable def Xs (θ : ℝ) : ℝ := ⨆ m, Xm m θ

theorem Xm_tendsto (θ : ℝ) : Tendsto (fun m => Xm m θ) atTop (𝓝 (Xs θ)) :=
  tendsto_atTop_ciSup (Xm_mono_m θ) (Xm_bdd θ)

theorem Xs_mem (θ : ℝ) : (qA : ℝ) ≤ Xs θ ∧ Xs θ ≤ qB :=
  ⟨le_trans (Xm_mem 0 θ).1 (le_ciSup (Xm_bdd θ) 0), ciSup_le (fun m => (Xm_mem m θ).2)⟩

/-- The functional equation. -/
theorem Xs_eq (θ : ℝ) : Xs θ = fmap (pred θ) (Xs (pred θ)) := by
  have h1 : Tendsto (fun m => Xm (m + 1) θ) atTop (𝓝 (Xs θ)) :=
    (Xm_tendsto θ).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m => Xm (m + 1) θ) atTop (𝓝 (fmap (pred θ) (Xs (pred θ)))) := by
    show Tendsto (fun m => fmap (pred θ) (Xm m (pred θ))) atTop _
    exact ((fmap_cont (pred θ)).tendsto _).comp (Xm_tendsto (pred θ))
  exact tendsto_nhds_unique h1 h2

theorem fmap_of_ge {θ : ℝ} (h0 : alpha ≤ θ) (h1 : θ < 1) (x : ℝ) : fmap (pred θ) x = Gr x := by
  rw [pred_of_ge h0 h1]; unfold fmap; rw [ite_eq_left (by linarith)]

theorem fmap_of_lt {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < alpha) (x : ℝ) : fmap (pred θ) x = Fr x := by
  rw [pred_of_lt h0 h1]; unfold fmap; rw [ite_eq_right (by linarith)]

/-- Across the cut `α` the images are strictly ordered. -/
theorem cross {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ < alpha) (h2 : alpha ≤ θ') (h3 : θ' < 1)
    (x x' : ℝ) (hx : (qA : ℝ) ≤ x ∧ x ≤ qB) (hx' : (qA : ℝ) ≤ x' ∧ x' ≤ qB) :
    fmap (pred θ) x < fmap (pred θ') x' := by
  rw [fmap_of_lt h0 h1, fmap_of_ge h2 h3]
  have := (Fr_bounds hx.1 hx.2).2.2
  have := (Gr_bounds hx'.1 hx'.2).1
  linarith

theorem Xm_mono_θ : ∀ (m : ℕ) {θ θ' : ℝ}, 0 ≤ θ → θ ≤ θ' → θ' < 1 → Xm m θ ≤ Xm m θ'
  | 0, _, _, _, _, _ => le_rfl
  | m + 1, θ, θ', h0, h1, h2 => by
    show fmap (pred θ) (Xm m (pred θ)) ≤ fmap (pred θ') (Xm m (pred θ'))
    have ha := alpha_bounds
    by_cases hθ : alpha ≤ θ
    · rw [fmap_of_ge hθ (by linarith), fmap_of_ge (by linarith) h2]
      apply Gr_strictMono.monotone
      rw [pred_of_ge hθ (by linarith), pred_of_ge (by linarith) h2]
      exact Xm_mono_θ m (by linarith) (by linarith) (by linarith)
    push Not at hθ
    by_cases hθ' : θ' < alpha
    · rw [fmap_of_lt h0 hθ, fmap_of_lt (by linarith) hθ']
      apply Fr_strictMono.monotone
      rw [pred_of_lt h0 hθ, pred_of_lt (by linarith) hθ']
      exact Xm_mono_θ m (by linarith) (by linarith) (by linarith)
    push Not at hθ'
    exact (cross h0 hθ hθ' h2 _ _ (Xm_mem m _) (Xm_mem m _)).le

theorem Xs_mono {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ') (h2 : θ' < 1) : Xs θ ≤ Xs θ' :=
  ciSup_mono (Xm_bdd θ') (fun m => Xm_mono_θ m h0 h1 h2)

theorem fract_one_alpha : Int.fract ((((0 : ℕ) : ℝ) + 1) * alpha) = alpha := by
  rw [Int.fract_eq_iff]
  exact ⟨alpha_bounds.1.le, by linarith [alpha_bounds.2], 0, by simp⟩

/-- Strictness: a point `fract ((j+1) α)` in `(θ, θ']` separates the two pasts. -/
theorem Xs_lt_of_sep : ∀ (j : ℕ) {θ θ' : ℝ}, 0 ≤ θ → θ' < 1 →
    θ < Int.fract (((j : ℝ) + 1) * alpha) → Int.fract (((j : ℝ) + 1) * alpha) ≤ θ' →
    Xs θ < Xs θ'
  | j, θ, θ', h0, h1, hs, hs' => by
    have ha := alpha_bounds
    have hθ1 : θ < 1 := by linarith
    have hθ'0 : 0 ≤ θ' := by linarith [Int.fract_nonneg (((j : ℝ) + 1) * alpha)]
    rw [Xs_eq θ, Xs_eq θ']
    -- the cross case
    by_cases hc : θ < alpha ∧ alpha ≤ θ'
    · exact cross h0 hc.1 hc.2 h1 _ _ (Xs_mem _) (Xs_mem _)
    match j with
    | 0 =>
      rw [fract_one_alpha] at hs hs'
      exact absurd ⟨hs, hs'⟩ hc
    | j + 1 =>
      have hp := pred_phase (j + 1)
      unfold phase at hp
      push_cast at hp
      set f := Int.fract (((j : ℝ) + 1 + 1) * alpha) with hf
      have hf0 : 0 ≤ f := Int.fract_nonneg _
      have hf1 : f < 1 := Int.fract_lt_one _
      push_cast at hs hs'
      by_cases hθ : alpha ≤ θ
      · have hfp : pred f = f - alpha := pred_of_ge (by linarith) hf1
        rw [fmap_of_ge hθ hθ1, fmap_of_ge (by linarith) h1]
        apply Gr_strictMono
        rw [pred_of_ge hθ hθ1, pred_of_ge (by linarith) h1]
        refine Xs_lt_of_sep j (by linarith) (by linarith) ?_ ?_
        · rw [← hp, hfp]; linarith
        · rw [← hp, hfp]; linarith
      · push Not at hθ
        have hθ' : θ' < alpha := by
          by_contra h; push Not at h; exact hc ⟨hθ, h⟩
        have hfp : pred f = f - alpha + 1 := pred_of_lt hf0 (by linarith)
        rw [fmap_of_lt h0 hθ, fmap_of_lt hθ'0 hθ']
        apply Fr_strictMono
        rw [pred_of_lt h0 hθ, pred_of_lt hθ'0 hθ']
        refine Xs_lt_of_sep j (by linarith) (by linarith) ?_ ?_
        · rw [← hp, hfp]; linarith
        · rw [← hp, hfp]; linarith

/-! ## Points of the orbit just below `c = 1 - α` -/

/-- `(1 - 2α)^(k+1) = a_k - n_k α`, starting from `(1, 2)` and `(a, n) ↦ (a + 2n, 2a + 5n)`. -/
def pw : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | k + 1 => ((pw k).1 + 2 * (pw k).2, 2 * (pw k).1 + 5 * (pw k).2)

theorem pw_spec : ∀ k : ℕ, (1 - 2 * alpha) ^ (k + 1) = (pw k).1 - (pw k).2 * alpha ∧ 2 ≤ (pw k).2
  | 0 => ⟨by simp [pw], by simp [pw]⟩
  | k + 1 => by
    obtain ⟨h, h2⟩ := pw_spec k
    refine ⟨?_, by simp only [pw]; omega⟩
    rw [pow_succ, h]
    simp only [pw]
    push_cast
    have := alpha_sq
    nlinarith

theorem exists_sep {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1 - alpha) :
    ∃ j : ℕ, θ < Int.fract (((j : ℝ) + 1) * alpha) ∧ Int.fract (((j : ℝ) + 1) * alpha) ≤ 1 - alpha := by
  have ha := alpha_bounds
  have hb0 : 0 < 1 - 2 * alpha := by linarith
  have hb1 : 1 - 2 * alpha < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - alpha - θ by linarith) hb1
  obtain ⟨hpw, hn⟩ := pw_spec k
  set δ := (1 - 2 * alpha) ^ (k + 1)
  have hδ0 : 0 < δ := pow_pos hb0 _
  have hδ : δ < 1 - alpha - θ := by
    have : δ ≤ (1 - 2 * alpha) ^ k := pow_le_pow_of_le_one hb0.le hb1.le (Nat.le_succ k)
    linarith
  refine ⟨(pw k).2 - 2, ?_⟩
  have hc : (((pw k).2 - 2 : ℕ) : ℝ) + 1 = ((pw k).2 : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hfr : Int.fract (((((pw k).2 - 2 : ℕ) : ℝ) + 1) * alpha) = 1 - alpha - δ := by
    rw [hc, Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ((pw k).1 : ℤ) - 1, ?_⟩
    push_cast
    linarith
  rw [hfr]; constructor <;> linarith

/-- **Strictness at the cut.** -/
theorem Xs_lt_c {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1 - alpha) : Xs θ < Xs (1 - alpha) := by
  obtain ⟨j, hj1, hj2⟩ := exists_sep h0 h1
  exact Xs_lt_of_sep j h0 (by linarith [alpha_bounds.1]) hj1 hj2

/-! ## The threshold and the coded orbit -/

/-- The threshold `T* = F (X (c))`, so the radius of D is `1 - H T*`. -/
noncomputable def Tstar : ℝ := Fr (Xs (1 - alpha))

/-- The starting section point. -/
noncomputable def xstar : ℝ := Xs 0

theorem entry_Xs {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : Entry Tstar (Xs θ) := by
  have ha := alpha_bounds
  have hc := Xs_mem (1 - alpha)
  have hF := Fr_bounds hc.1 hc.2
  have hm := Xs_mem θ
  refine ⟨hF.2.1.le, hF.2.2.le, hm.1, hm.2, ?_⟩
  rw [Xs_eq θ]
  have hp0 : 0 ≤ pred θ := Int.fract_nonneg _
  have hp1 : pred θ < 1 := Int.fract_lt_one _
  unfold fmap
  split_ifs with h
  · have := (Gr_bounds (Xs_mem (pred θ)).1 (Xs_mem (pred θ)).2).1
    unfold Tstar; linarith
  · push Not at h
    exact Fr_strictMono.monotone (Xs_mono (by linarith) h hp1)

theorem phase_bounds (k : ℕ) : 0 ≤ phase k ∧ phase k < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The executed blocks follow the rotation: section point `k` is `X (fract (k α))`, and block `k`
is long exactly when `fract (k α) < 1 - α`. -/
theorem sec_phase (k : ℕ) :
    sec Tstar xstar k = Xs (phase k) ∧
    blen Tstar (sec Tstar xstar k) = if phase k < 1 - alpha then 34 else 33 := by
  have key : ∀ k, sec Tstar xstar k = Xs (phase k) := by
    intro k
    induction k with
    | zero => simp [sec, xstar, phase]
    | succ k ih =>
      rw [sec, ih, Xs_eq (phase (k + 1)), pred_phase]
      obtain ⟨p0, p1⟩ := phase_bounds k
      unfold nextx fmap
      by_cases h : phase k < 1 - alpha
      · rw [ite_eq_left h, ite_eq_right]
        exact not_le.2 (Fr_strictMono (Xs_lt_c p0 h))
      · rw [ite_eq_right h, ite_eq_left]
        push Not at h
        exact Fr_strictMono.monotone (Xs_mono (by linarith [alpha_bounds.2]) h p1)
  refine ⟨key k, ?_⟩
  rw [key k]
  obtain ⟨p0, p1⟩ := phase_bounds k
  unfold blen
  by_cases h : phase k < 1 - alpha
  · rw [ite_eq_left h, ite_eq_right]
    exact not_le.2 (Fr_strictMono (Xs_lt_c p0 h))
  · rw [ite_eq_right h, ite_eq_left]
    push Not at h
    exact Fr_strictMono.monotone (Xs_mono (by linarith [alpha_bounds.2]) h p1)

theorem entry_star : Entry Tstar xstar := entry_Xs le_rfl one_pos

end BoundedInfluence
