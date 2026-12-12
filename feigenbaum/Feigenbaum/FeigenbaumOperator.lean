import Feigenbaum.FeigenbaumSubst

/-!
# The period-doubling renormalisation operator in coefficient form

An even map `g` of `[-1,1]` is written `g x = f (x ^ 2)`, and `f` is expanded about `z = 1`
with radius `5/2`: `f z = ∑ a k * ((z - 1) / (5/2)) ^ k`, `a : X`. With `λ = -f 1 = -(a 0)` the
doubling operator `g ↦ -λ⁻¹ g ∘ g ∘ (λ ·)` becomes

`T a = (-λ⁻¹) • sub a ((2/5) • ((sub a (sig λ)) ^ 2 - 1))`, `sig λ = λ² • (2/5 + w) - 2/5`.

The main result `T_nearLin` is a first-order expansion of `T` on a small ball around a base
point `fb`, with the explicit linear part `Lfun fb` and remainder constant `10 ^ 6 * r`.
All constants are deliberately crude: the ball used in the proof has radius below `10⁻¹²`.
-/

namespace Feigenbaum

/-- The series `2/5 + t`, i.e. `z / (5/2)` in the variable `t = (z - 1) / (5/2)`. -/
noncomputable def c1 : X := (2 / 5 : ℝ) • (1 : X) + w

theorem norm_c1_le : ‖c1‖ ≤ 7 / 5 := by
  unfold c1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_one, norm_w, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  norm_num

/-- The inner scaling `z ↦ λ² z` in the variable `t`. -/
noncomputable def sig (l : ℝ) : X := (l ^ 2) • c1 - (2 / 5 : ℝ) • (1 : X)

/-- `λ = -f 1`, minus the zeroth coefficient. -/
noncomputable def lam (f : X) : ℝ := -(c0 f)

theorem lam_sub (f g : X) : lam (f - g) = lam f - lam g := by
  simp only [lam, map_sub]; ring

theorem abs_lam_le (f : X) : |lam f| ≤ ‖f‖ := by
  simpa [lam] using abs_c0_le f

theorem sig_sub_sig (l1 l2 : ℝ) : sig l1 - sig l2 = (l1 ^ 2 - l2 ^ 2) • c1 := by
  unfold sig; module

theorem norm_sig_le {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 2 / 5) : ‖sig l‖ ≤ 1 / 2 := by
  have e1 : sig l = ((2 / 5) * (l ^ 2 - 1)) • (1 : X) + (l ^ 2) • w := by
    unfold sig c1; module
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_one, norm_w, Real.norm_eq_abs, Real.norm_eq_abs]
  have hl2 : l ^ 2 ≤ 4 / 25 := by nlinarith
  have hl0 : 0 ≤ l ^ 2 := sq_nonneg l
  rw [abs_of_nonpos (by nlinarith), abs_of_nonneg hl0]
  nlinarith

/-- `f (λ² z)` in coefficient form. -/
noncomputable def pOf (f : X) : X := sub f (sig (lam f))

/-- `(f (λ² z) ^ 2 - 1) / (5/2)` in coefficient form. -/
noncomputable def qOf (f : X) : X := (2 / 5 : ℝ) • (pOf f ^ 2 - 1)

/-- `f (f (λ² z) ^ 2)` in coefficient form. -/
noncomputable def cOf (f : X) : X := sub f (qOf f)

/-- The renormalisation operator. -/
noncomputable def T (f : X) : X := (-(lam f)⁻¹) • cOf f

/-! ### The linear part at a base point -/

noncomputable def Vfun (fb d : X) : X := (2 * lam fb * lam d) • c1

noncomputable def Pfun (fb d : X) : X :=
  sub d (sig (lam fb)) + dsub fb (sig (lam fb)) * Vfun fb d

noncomputable def Qfun (fb d : X) : X := (4 / 5 : ℝ) • (pOf fb * Pfun fb d)

noncomputable def Cfun (fb d : X) : X := sub d (qOf fb) + dsub fb (qOf fb) * Qfun fb d

/-- The derivative of `T` at `fb` in the direction `d`. -/
noncomputable def Lfun (fb d : X) : X :=
  (lam d * ((lam fb)⁻¹) ^ 2) • cOf fb - (lam fb)⁻¹ • Cfun fb d

/-! ### A generic substitution stage -/

theorem stage_sub {ρ cc η : ℝ} {fb f1 f2 v1 v2 vb Vd : X} (h1 : ρ < 1)
    (hcc : 1 / (1 - ρ) ≤ cc)
    (hv1 : ‖v1‖ ≤ ρ) (hv2 : ‖v2‖ ≤ ρ) (hvb : ‖vb‖ ≤ ρ)
    (h1b : ‖v1 - vb‖ ≤ η) (h2b : ‖v2 - vb‖ ≤ η) :
    ‖sub f1 v1 - sub f2 v2 - (sub (f1 - f2) vb + dsub fb vb * Vd)‖
      ≤ ‖f1 - f2‖ * (cc * η) + ‖fb‖ * (2 * cc ^ 2 * η * ‖v1 - v2‖)
        + ‖f2 - fb‖ * (cc * ‖v1 - v2‖) + ‖fb‖ * cc * ‖v1 - v2 - Vd‖ := by
  have hv1' : ‖v1‖ ≤ 1 := hv1.trans h1.le
  have hv2' : ‖v2‖ ≤ 1 := hv2.trans h1.le
  have hvb' : ‖vb‖ ≤ 1 := hvb.trans h1.le
  have hpos : 0 < 1 - ρ := by linarith
  have hc0 : 0 ≤ 1 / (1 - ρ) := by positivity
  have hcc0 : 0 ≤ cc := hc0.trans hcc
  have hη : 0 ≤ η := (norm_nonneg _).trans h1b
  have e : sub f1 v1 - sub f2 v2 - (sub (f1 - f2) vb + dsub fb vb * Vd)
      = (sub (f1 - f2) v1 - sub (f1 - f2) vb)
        + (sub fb v1 - sub fb v2 - dsub fb vb * (v1 - v2))
        + (sub (f2 - fb) v1 - sub (f2 - fb) v2)
        + dsub fb vb * (v1 - v2 - Vd) := by
    rw [sub_sub' hv1' f1 f2, sub_sub' hvb' f1 f2, sub_sub' hv1' f2 fb, sub_sub' hv2' f2 fb]
    ring
  rw [e]
  have t1 : ‖sub (f1 - f2) v1 - sub (f1 - f2) vb‖ ≤ ‖f1 - f2‖ * (cc * η) := by
    refine (norm_sub_sub_le h1 hv1 hvb (f1 - f2)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hcc h1b (norm_nonneg _) hcc0) (norm_nonneg _)
  have t2 : ‖sub fb v1 - sub fb v2 - dsub fb vb * (v1 - v2)‖
      ≤ ‖fb‖ * (2 * cc ^ 2 * η * ‖v1 - v2‖) := by
    refine (norm_sub_second h1 hv1 hv2 hvb h1b h2b fb).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsq : (1 / (1 - ρ)) ^ 2 ≤ cc ^ 2 := pow_le_pow_left₀ hc0 hcc 2
    have hn : 0 ≤ ‖v1 - v2‖ := norm_nonneg _
    have : 2 * (1 / (1 - ρ)) ^ 2 * η ≤ 2 * cc ^ 2 * η :=
      mul_le_mul_of_nonneg_right (by linarith) hη
    exact mul_le_mul_of_nonneg_right this hn
  have t3 : ‖sub (f2 - fb) v1 - sub (f2 - fb) v2‖ ≤ ‖f2 - fb‖ * (cc * ‖v1 - v2‖) := by
    refine (norm_sub_sub_le h1 hv1 hv2 (f2 - fb)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc (norm_nonneg _))
      (norm_nonneg _)
  have t4 : ‖dsub fb vb * (v1 - v2 - Vd)‖ ≤ ‖fb‖ * cc * ‖v1 - v2 - Vd‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_dsub_le h1 hvb fb).trans (mul_le_mul_of_nonneg_left hcc (norm_nonneg _))
  calc _ ≤ ‖sub (f1 - f2) v1 - sub (f1 - f2) vb‖
          + ‖sub fb v1 - sub fb v2 - dsub fb vb * (v1 - v2)‖
          + ‖sub (f2 - fb) v1 - sub (f2 - fb) v2‖
          + ‖dsub fb vb * (v1 - v2 - Vd)‖ := norm_add₄_le
    _ ≤ _ := add_le_add (add_le_add (add_le_add t1 t2) t3) t4

theorem stage_lip {ρ cc : ℝ} {f1 f2 v1 v2 : X} (h1 : ρ < 1) (hcc : 1 / (1 - ρ) ≤ cc)
    (hv1 : ‖v1‖ ≤ ρ) (hv2 : ‖v2‖ ≤ ρ) :
    ‖sub f1 v1 - sub f2 v2‖ ≤ ‖f1 - f2‖ + ‖f2‖ * (cc * ‖v1 - v2‖) := by
  have hv1' : ‖v1‖ ≤ 1 := hv1.trans h1.le
  have e : sub f1 v1 - sub f2 v2 = sub (f1 - f2) v1 + (sub f2 v1 - sub f2 v2) := by
    rw [sub_sub' hv1' f1 f2]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le hv1' _) ?_)
  refine (norm_sub_sub_le h1 hv1 hv2 f2).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc (norm_nonneg _))
    (norm_nonneg _)

/-! ### The numerical hypotheses on the base point -/

/-- Hypotheses on the base point `fb` and the radius `r`. -/
structure Hyp (fb : X) (r : ℝ) : Prop where
  r0 : 0 ≤ r
  r1 : r ≤ 1 / 10 ^ 6
  F : ‖fb‖ + r ≤ 5
  l1 : 39 / 100 ≤ lam fb - r
  l2 : lam fb + r ≤ 2 / 5
  q : ‖qOf fb‖ ≤ 694 / 1000

variable {fb f f1 f2 : X} {r : ℝ}

theorem Hyp.self_mem (h : Hyp fb r) : ‖fb - fb‖ ≤ r := by simpa using h.r0

theorem Hyp.norm_le (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : ‖f‖ ≤ 5 := by
  have := norm_le_insert' f fb
  linarith [h.F]

theorem Hyp.abs_lam (_h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : |lam f - lam fb| ≤ r := by
  rw [← lam_sub]
  exact (abs_lam_le _).trans hf

theorem Hyp.lam_lo (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : 39 / 100 ≤ lam f := by
  have := abs_le.mp (h.abs_lam hf)
  linarith [h.l1]

theorem Hyp.lam_hi (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : lam f ≤ 2 / 5 := by
  have := abs_le.mp (h.abs_lam hf)
  linarith [h.l2]

theorem Hyp.norm_sig (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : ‖sig (lam f)‖ ≤ 1 / 2 :=
  norm_sig_le (by linarith [h.lam_lo hf]) (h.lam_hi hf)

theorem abs_lam_sub_le (f1 f2 : X) : |lam f1 - lam f2| ≤ ‖f1 - f2‖ := by
  rw [← lam_sub]; exact abs_lam_le _

theorem sig_stage (h : Hyp fb r) (h1 : ‖f1 - fb‖ ≤ r) (h2 : ‖f2 - fb‖ ≤ r) :
    ‖sig (lam f1) - sig (lam f2)‖ ≤ 28 / 25 * ‖f1 - f2‖ ∧
    ‖sig (lam f1) - sig (lam f2) - Vfun fb (f1 - f2)‖ ≤ 14 / 5 * r * ‖f1 - f2‖ := by
  have hd := abs_lam_sub_le f1 f2
  have a1 := abs_le.mp (h.abs_lam h1)
  have a2 := abs_le.mp (h.abs_lam h2)
  have l1lo := h.lam_lo h1
  have l1hi := h.lam_hi h1
  have l2lo := h.lam_lo h2
  have l2hi := h.lam_hi h2
  have hD : 0 ≤ ‖f1 - f2‖ := norm_nonneg _
  constructor
  · rw [sig_sub_sig, norm_smul, Real.norm_eq_abs]
    have e : lam f1 ^ 2 - lam f2 ^ 2 = (lam f1 - lam f2) * (lam f1 + lam f2) := by ring
    rw [e, abs_mul]
    have hs : |lam f1 + lam f2| ≤ 4 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |lam f1 - lam f2| * |lam f1 + lam f2| * ‖c1‖
        ≤ ‖f1 - f2‖ * (4 / 5) * (7 / 5) :=
          mul_le_mul (mul_le_mul hd hs (abs_nonneg _) hD) norm_c1_le (norm_nonneg _)
            (mul_nonneg hD (by norm_num))
      _ = 28 / 25 * ‖f1 - f2‖ := by ring
  · have e : sig (lam f1) - sig (lam f2) - Vfun fb (f1 - f2)
        = ((lam f1 - lam f2) * (lam f1 + lam f2 - 2 * lam fb)) • c1 := by
      rw [sig_sub_sig, Vfun, lam_sub]; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
    have hs : |lam f1 + lam f2 - 2 * lam fb| ≤ 2 * r := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |lam f1 - lam f2| * |lam f1 + lam f2 - 2 * lam fb| * ‖c1‖
        ≤ ‖f1 - f2‖ * (2 * r) * (7 / 5) :=
          mul_le_mul (mul_le_mul hd hs (abs_nonneg _) hD) norm_c1_le (norm_nonneg _)
            (mul_nonneg hD (by linarith [h.r0]))
      _ = 14 / 5 * r * ‖f1 - f2‖ := by ring

theorem p_stage (h : Hyp fb r) (h1 : ‖f1 - fb‖ ≤ r) (h2 : ‖f2 - fb‖ ≤ r) :
    ‖pOf f1 - pOf f2‖ ≤ 61 / 5 * ‖f1 - f2‖ ∧
    ‖pOf f1 - pOf f2 - Pfun fb (f1 - f2)‖ ≤ 83 * r * ‖f1 - f2‖ := by
  have hD : 0 ≤ ‖f1 - f2‖ := norm_nonneg _
  have hr0 := h.r0
  have hrho : (1 / 2 : ℝ) < 1 := by norm_num
  have hcc : (1 : ℝ) / (1 - 1 / 2) ≤ 2 := by norm_num
  obtain ⟨hv12, hrem⟩ := sig_stage h h1 h2
  have hv1b : ‖sig (lam f1) - sig (lam fb)‖ ≤ 28 / 25 * r :=
    (sig_stage h h1 h.self_mem).1.trans (by nlinarith)
  have hv2b : ‖sig (lam f2) - sig (lam fb)‖ ≤ 28 / 25 * r :=
    (sig_stage h h2 h.self_mem).1.trans (by nlinarith)
  have hfb : ‖fb‖ ≤ 5 := h.norm_le h.self_mem
  have hf2 : ‖f2‖ ≤ 5 := h.norm_le h2
  constructor
  · refine (stage_lip hrho hcc (h.norm_sig h1) (h.norm_sig h2)).trans ?_
    have : ‖f2‖ * (2 * ‖sig (lam f1) - sig (lam f2)‖) ≤ 5 * (2 * (28 / 25 * ‖f1 - f2‖)) :=
      mul_le_mul hf2 (by linarith) (by positivity) (by norm_num)
    linarith
  · have hs := stage_sub (fb := fb) (f1 := f1) (f2 := f2) (Vd := Vfun fb (f1 - f2)) hrho hcc
      (h.norm_sig h1) (h.norm_sig h2) (h.norm_sig h.self_mem) hv1b hv2b
    have e : pOf f1 - pOf f2 - Pfun fb (f1 - f2)
        = sub f1 (sig (lam f1)) - sub f2 (sig (lam f2))
          - (sub (f1 - f2) (sig (lam fb)) + dsub fb (sig (lam fb)) * Vfun fb (f1 - f2)) := rfl
    rw [e]
    refine hs.trans ?_
    have b2 : ‖fb‖ * (2 * 2 ^ 2 * (28 / 25 * r) * ‖sig (lam f1) - sig (lam f2)‖)
        ≤ 5 * (2 * 2 ^ 2 * (28 / 25 * r) * (28 / 25 * ‖f1 - f2‖)) :=
      mul_le_mul hfb (mul_le_mul_of_nonneg_left hv12 (by positivity)) (by positivity)
        (by norm_num)
    have b3 : ‖f2 - fb‖ * (2 * ‖sig (lam f1) - sig (lam f2)‖)
        ≤ r * (2 * (28 / 25 * ‖f1 - f2‖)) :=
      mul_le_mul h2 (by linarith) (by positivity) hr0
    have b4 : ‖fb‖ * 2 * ‖sig (lam f1) - sig (lam f2) - Vfun fb (f1 - f2)‖
        ≤ 5 * 2 * (14 / 5 * r * ‖f1 - f2‖) :=
      mul_le_mul (by linarith) hrem (norm_nonneg _) (by norm_num)
    have hrD : 0 ≤ r * ‖f1 - f2‖ := mul_nonneg hr0 hD
    nlinarith

theorem Hyp.norm_pOf (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : ‖pOf f‖ ≤ 5 :=
  (norm_sub_le ((h.norm_sig hf).trans (by norm_num)) f).trans (h.norm_le hf)

theorem q_stage (h : Hyp fb r) (h1 : ‖f1 - fb‖ ≤ r) (h2 : ‖f2 - fb‖ ≤ r) :
    ‖qOf f1 - qOf f2‖ ≤ 244 / 5 * ‖f1 - f2‖ ∧
    ‖qOf f1 - qOf f2 - Qfun fb (f1 - f2)‖ ≤ 452 * r * ‖f1 - f2‖ := by
  have hD : 0 ≤ ‖f1 - f2‖ := norm_nonneg _
  have hr0 := h.r0
  obtain ⟨hp12, hprem⟩ := p_stage h h1 h2
  have hp1b : ‖pOf f1 - pOf fb‖ ≤ 61 / 5 * r := (p_stage h h1 h.self_mem).1.trans (by nlinarith)
  have hp2b : ‖pOf f2 - pOf fb‖ ≤ 61 / 5 * r := (p_stage h h2 h.self_mem).1.trans (by nlinarith)
  have hp1 := h.norm_pOf h1
  have hp2 := h.norm_pOf h2
  have hpb := h.norm_pOf h.self_mem
  constructor
  · have e : qOf f1 - qOf f2 = (2 / 5 : ℝ) • ((pOf f1 - pOf f2) * (pOf f1 + pOf f2)) := by
      unfold qOf; rw [← smul_sub]; congr 1; ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    have hsum : ‖pOf f1 + pOf f2‖ ≤ 10 := (norm_add_le _ _).trans (by linarith)
    have : ‖(pOf f1 - pOf f2) * (pOf f1 + pOf f2)‖ ≤ 61 / 5 * ‖f1 - f2‖ * 10 :=
      (norm_mul_le _ _).trans (mul_le_mul hp12 hsum (norm_nonneg _) (by positivity))
    linarith
  · have e : qOf f1 - qOf f2 - Qfun fb (f1 - f2)
        = (2 / 5 : ℝ) • ((pOf f1 - pOf f2) * ((pOf f1 - pOf fb) + (pOf f2 - pOf fb))
            + (pOf fb * (pOf f1 - pOf f2 - Pfun fb (f1 - f2))
              + pOf fb * (pOf f1 - pOf f2 - Pfun fb (f1 - f2)))) := by
      have e4 : (4 / 5 : ℝ) • (pOf fb * Pfun fb (f1 - f2))
          = (2 / 5 : ℝ) • (pOf fb * Pfun fb (f1 - f2) + pOf fb * Pfun fb (f1 - f2)) := by
        module
      unfold qOf Qfun
      rw [e4, ← smul_sub, ← smul_sub]; congr 1; ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    have hA : ‖(pOf f1 - pOf f2) * ((pOf f1 - pOf fb) + (pOf f2 - pOf fb))‖
        ≤ 61 / 5 * ‖f1 - f2‖ * (61 / 5 * r + 61 / 5 * r) :=
      (norm_mul_le _ _).trans (mul_le_mul hp12 ((norm_add_le _ _).trans (add_le_add hp1b hp2b))
        (norm_nonneg _) (by positivity))
    have hB : ‖pOf fb * (pOf f1 - pOf f2 - Pfun fb (f1 - f2))‖ ≤ 5 * (83 * r * ‖f1 - f2‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hpb hprem (norm_nonneg _) (by norm_num))
    have hsum := (norm_add_le ((pOf f1 - pOf f2) * ((pOf f1 - pOf fb) + (pOf f2 - pOf fb)))
        (pOf fb * (pOf f1 - pOf f2 - Pfun fb (f1 - f2))
          + pOf fb * (pOf f1 - pOf f2 - Pfun fb (f1 - f2)))).trans
      (add_le_add hA ((norm_add_le _ _).trans (add_le_add hB hB)))
    have hrD : 0 ≤ r * ‖f1 - f2‖ := mul_nonneg hr0 hD
    nlinarith

theorem Hyp.norm_qOf (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : ‖qOf f‖ ≤ 7 / 10 := by
  have h1 := (q_stage h hf h.self_mem).1
  have h2 := norm_le_insert' (qOf f) (qOf fb)
  have hq := h.q
  have hr1 := h.r1
  have hr0 := h.r0
  have : 244 / 5 * ‖f - fb‖ ≤ 244 / 5 * (1 / 10 ^ 6) := by linarith
  norm_num at this
  linarith

theorem c_stage (h : Hyp fb r) (h1 : ‖f1 - fb‖ ≤ r) (h2 : ‖f2 - fb‖ ≤ r) :
    ‖cOf f1 - cOf f2‖ ≤ 815 * ‖f1 - f2‖ ∧
    ‖cOf f1 - cOf f2 - Cfun fb (f1 - f2)‖ ≤ 272500 * r * ‖f1 - f2‖ := by
  have hD : 0 ≤ ‖f1 - f2‖ := norm_nonneg _
  have hr0 := h.r0
  have hrho : (7 / 10 : ℝ) < 1 := by norm_num
  have hcc : (1 : ℝ) / (1 - 7 / 10) ≤ 10 / 3 := by norm_num
  obtain ⟨hv12, hrem⟩ := q_stage h h1 h2
  have hv1b : ‖qOf f1 - qOf fb‖ ≤ 244 / 5 * r := (q_stage h h1 h.self_mem).1.trans (by nlinarith)
  have hv2b : ‖qOf f2 - qOf fb‖ ≤ 244 / 5 * r := (q_stage h h2 h.self_mem).1.trans (by nlinarith)
  have hfb : ‖fb‖ ≤ 5 := h.norm_le h.self_mem
  have hf2 : ‖f2‖ ≤ 5 := h.norm_le h2
  constructor
  · refine (stage_lip hrho hcc (h.norm_qOf h1) (h.norm_qOf h2)).trans ?_
    have : ‖f2‖ * (10 / 3 * ‖qOf f1 - qOf f2‖) ≤ 5 * (10 / 3 * (244 / 5 * ‖f1 - f2‖)) :=
      mul_le_mul hf2 (by linarith) (by positivity) (by norm_num)
    linarith
  · have hs := stage_sub (fb := fb) (f1 := f1) (f2 := f2) (Vd := Qfun fb (f1 - f2)) hrho hcc
      (h.norm_qOf h1) (h.norm_qOf h2) (h.norm_qOf h.self_mem) hv1b hv2b
    have e : cOf f1 - cOf f2 - Cfun fb (f1 - f2)
        = sub f1 (qOf f1) - sub f2 (qOf f2)
          - (sub (f1 - f2) (qOf fb) + dsub fb (qOf fb) * Qfun fb (f1 - f2)) := rfl
    rw [e]
    refine hs.trans ?_
    have b2 : ‖fb‖ * (2 * (10 / 3) ^ 2 * (244 / 5 * r) * ‖qOf f1 - qOf f2‖)
        ≤ 5 * (2 * (10 / 3) ^ 2 * (244 / 5 * r) * (244 / 5 * ‖f1 - f2‖)) :=
      mul_le_mul hfb (mul_le_mul_of_nonneg_left hv12 (by positivity)) (by positivity)
        (by norm_num)
    have b3 : ‖f2 - fb‖ * (10 / 3 * ‖qOf f1 - qOf f2‖)
        ≤ r * (10 / 3 * (244 / 5 * ‖f1 - f2‖)) :=
      mul_le_mul h2 (by linarith) (by positivity) hr0
    have b4 : ‖fb‖ * (10 / 3) * ‖qOf f1 - qOf f2 - Qfun fb (f1 - f2)‖
        ≤ 5 * (10 / 3) * (452 * r * ‖f1 - f2‖) :=
      mul_le_mul (by linarith) hrem (norm_nonneg _) (by norm_num)
    have hrD : 0 ≤ r * ‖f1 - f2‖ := mul_nonneg hr0 hD
    nlinarith

theorem Hyp.norm_cOf (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) : ‖cOf f‖ ≤ 5 :=
  (norm_sub_le ((h.norm_qOf hf).trans (by norm_num)) f).trans (h.norm_le hf)

theorem Hyp.norm_Cfun (h : Hyp fb r) (d : X) : ‖Cfun fb d‖ ≤ 815 * ‖d‖ := by
  -- crude operator bound for the linear part, obtained from the pieces
  have hD : 0 ≤ ‖d‖ := norm_nonneg _
  have hs := h.norm_sig h.self_mem
  have hq := h.norm_qOf h.self_mem
  have hfb : ‖fb‖ ≤ 5 := h.norm_le h.self_mem
  have hlb1 := h.lam_lo h.self_mem
  have hlb2 := h.lam_hi h.self_mem
  have hV : ‖Vfun fb d‖ ≤ 28 / 25 * ‖d‖ := by
    unfold Vfun
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam fb)]
    have h1 : 2 * lam fb * |lam d| ≤ 2 * (2 / 5) * ‖d‖ :=
      mul_le_mul (by linarith) (abs_lam_le d) (abs_nonneg _) (by norm_num)
    calc 2 * lam fb * |lam d| * ‖c1‖ ≤ 2 * (2 / 5) * ‖d‖ * (7 / 5) :=
          mul_le_mul h1 norm_c1_le (norm_nonneg _) (by positivity)
      _ = 28 / 25 * ‖d‖ := by ring
  have hGs : ‖dsub fb (sig (lam fb))‖ ≤ 5 * 2 := by
    refine (norm_dsub_le (by norm_num : (1 / 2 : ℝ) < 1) hs fb).trans ?_
    have : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right hfb (by norm_num)
  have hP : ‖Pfun fb d‖ ≤ 61 / 5 * ‖d‖ := by
    unfold Pfun
    refine (norm_add_le _ _).trans ?_
    have a := norm_sub_le (hs.trans (by norm_num)) d
    have b : ‖dsub fb (sig (lam fb)) * Vfun fb d‖ ≤ 5 * 2 * (28 / 25 * ‖d‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hGs hV (norm_nonneg _) (by norm_num))
    linarith
  have hQ : ‖Qfun fb d‖ ≤ 244 / 5 * ‖d‖ := by
    unfold Qfun
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have : ‖pOf fb * Pfun fb d‖ ≤ 5 * (61 / 5 * ‖d‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (h.norm_pOf h.self_mem) hP (norm_nonneg _)
        (by norm_num))
    linarith
  have hGq : ‖dsub fb (qOf fb)‖ ≤ 5 * (10 / 3) := by
    refine (norm_dsub_le (by norm_num : (7 / 10 : ℝ) < 1) hq fb).trans ?_
    have : (1 : ℝ) / (1 - 7 / 10) = 10 / 3 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right hfb (by norm_num)
  unfold Cfun
  refine (norm_add_le _ _).trans ?_
  have a := norm_sub_le (hq.trans (by norm_num)) d
  have b : ‖dsub fb (qOf fb) * Qfun fb d‖ ≤ 5 * (10 / 3) * (244 / 5 * ‖d‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hGq hQ (norm_nonneg _) (by norm_num))
  linarith

/-- First-order expansion of `T` on the ball of radius `r` around `fb`. -/
theorem T_nearLin (h : Hyp fb r) (h1 : ‖f1 - fb‖ ≤ r) (h2 : ‖f2 - fb‖ ≤ r) :
    ‖T f1 - T f2 - Lfun fb (f1 - f2)‖ ≤ 10 ^ 6 * r * ‖f1 - f2‖ := by
  have hD : 0 ≤ ‖f1 - f2‖ := norm_nonneg _
  have hr0 := h.r0
  obtain ⟨_, hcrem⟩ := c_stage h h1 h2
  have hc2b : ‖cOf f2 - cOf fb‖ ≤ 815 * r := (c_stage h h2 h.self_mem).1.trans (by nlinarith)
  have hcb := h.norm_cOf h.self_mem
  have hCd := h.norm_Cfun (f1 - f2)
  have l1lo := h.lam_lo h1
  have l2lo := h.lam_lo h2
  have lblo := h.lam_lo h.self_mem
  have l1b := abs_le.mp (h.abs_lam h1)
  have l2b := abs_le.mp (h.abs_lam h2)
  have hd := abs_lam_sub_le f1 f2
  -- the three inverses
  obtain ⟨a1, ha1⟩ : ∃ a : ℝ, a = (lam f1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : ℝ, a = (lam f2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ a : ℝ, a = (lam fb)⁻¹ := ⟨_, rfl⟩
  have h1ne : lam f1 ≠ 0 := by linarith
  have h2ne : lam f2 ≠ 0 := by linarith
  have hbne : lam fb ≠ 0 := by linarith
  have m1 : a1 * lam f1 = 1 := by rw [ha1]; field_simp
  have m2 : a2 * lam f2 = 1 := by rw [ha2]; field_simp
  have mb : ab * lam fb = 1 := by rw [hab]; field_simp
  have a1pos : 0 < a1 := by rw [ha1]; positivity
  have a2pos : 0 < a2 := by rw [ha2]; positivity
  have abpos : 0 < ab := by rw [hab]; positivity
  have a1le : a1 ≤ 100 / 39 := by nlinarith
  have a2le : a2 ≤ 100 / 39 := by nlinarith
  have able : ab ≤ 100 / 39 := by nlinarith
  have rel12 : a2 - a1 = (lam f1 - lam f2) * a1 * a2 := by
    linear_combination (-a2) * m1 + a1 * m2
  have rel1b : ab - a1 = (lam f1 - lam fb) * a1 * ab := by
    linear_combination (-ab) * m1 + a1 * mb
  have rel2b : ab - a2 = (lam f2 - lam fb) * a2 * ab := by
    linear_combination (-ab) * m2 + a2 * mb
  have e : T f1 - T f2 - Lfun fb (f1 - f2)
      = (-a1) • (cOf f1 - cOf f2 - Cfun fb (f1 - f2)) + (ab - a1) • Cfun fb (f1 - f2)
        + (lam f1 - lam f2) • ((a1 * a2) • (cOf f2 - cOf fb) + (a1 * a2 - ab ^ 2) • cOf fb) := by
    unfold T Lfun
    rw [lam_sub, ← ha1, ← ha2, ← hab]
    have h2' : a2 = a1 + (lam f1 - lam f2) * a1 * a2 := by linarith
    have key : (-a2) • cOf f2 = (-(a1 + (lam f1 - lam f2) * a1 * a2)) • cOf f2 := by
      rw [← h2']
    rw [key]
    module
  rw [e]
  have habs1 : |ab - a1| ≤ r * (100 / 39) ^ 2 := by
    rw [rel1b, abs_mul, abs_mul, abs_of_pos a1pos, abs_of_pos abpos]
    have hl : |lam f1 - lam fb| ≤ r := h.abs_lam h1
    calc |lam f1 - lam fb| * a1 * ab ≤ r * (100 / 39) * (100 / 39) :=
          mul_le_mul (mul_le_mul hl a1le a1pos.le hr0) able abpos.le (by positivity)
      _ = r * (100 / 39) ^ 2 := by ring
  have habs2 : |ab - a2| ≤ r * (100 / 39) ^ 2 := by
    rw [rel2b, abs_mul, abs_mul, abs_of_pos a2pos, abs_of_pos abpos]
    have hl : |lam f2 - lam fb| ≤ r := h.abs_lam h2
    calc |lam f2 - lam fb| * a2 * ab ≤ r * (100 / 39) * (100 / 39) :=
          mul_le_mul (mul_le_mul hl a2le a2pos.le hr0) able abpos.le (by positivity)
      _ = r * (100 / 39) ^ 2 := by ring
  have hprod : a1 * a2 ≤ (100 / 39) ^ 2 := by
    calc a1 * a2 ≤ (100 / 39) * (100 / 39) := mul_le_mul a1le a2le a2pos.le (by norm_num)
      _ = (100 / 39) ^ 2 := by ring
  have habs3 : |a1 * a2 - ab ^ 2| ≤ 2 * r * (100 / 39) ^ 3 := by
    have e3 : a1 * a2 - ab ^ 2 = a1 * (a2 - ab) + ab * (a1 - ab) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos a1pos, abs_of_pos abpos, abs_sub_comm a2 ab,
      abs_sub_comm a1 ab]
    have t1 : a1 * |ab - a2| ≤ (100 / 39) * (r * (100 / 39) ^ 2) :=
      mul_le_mul a1le habs2 (abs_nonneg _) (by norm_num)
    have t2 : ab * |ab - a1| ≤ (100 / 39) * (r * (100 / 39) ^ 2) :=
      mul_le_mul able habs1 (abs_nonneg _) (by norm_num)
    calc a1 * |ab - a2| + ab * |ab - a1|
        ≤ (100 / 39) * (r * (100 / 39) ^ 2) + (100 / 39) * (r * (100 / 39) ^ 2) :=
          add_le_add t1 t2
      _ = 2 * r * (100 / 39) ^ 3 := by ring
  have N1 : ‖(-a1) • (cOf f1 - cOf f2 - Cfun fb (f1 - f2))‖
      ≤ (100 / 39) * (272500 * r * ‖f1 - f2‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos a1pos]
    exact mul_le_mul a1le hcrem (norm_nonneg _) (by norm_num)
  have N2 : ‖(ab - a1) • Cfun fb (f1 - f2)‖ ≤ (r * (100 / 39) ^ 2) * (815 * ‖f1 - f2‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul habs1 hCd (norm_nonneg _) (by positivity)
  have N3a : ‖(a1 * a2) • (cOf f2 - cOf fb)‖ ≤ (100 / 39) ^ 2 * (815 * r) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos a1pos a2pos)]
    exact mul_le_mul hprod hc2b (norm_nonneg _) (by positivity)
  have N3b : ‖(a1 * a2 - ab ^ 2) • cOf fb‖ ≤ (2 * r * (100 / 39) ^ 3) * 5 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul habs3 hcb (norm_nonneg _) (by positivity)
  have N3 : ‖(lam f1 - lam f2) • ((a1 * a2) • (cOf f2 - cOf fb) + (a1 * a2 - ab ^ 2) • cOf fb)‖
      ≤ ‖f1 - f2‖ * ((100 / 39) ^ 2 * (815 * r) + (2 * r * (100 / 39) ^ 3) * 5) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hd ((norm_add_le _ _).trans (add_le_add N3a N3b)) (norm_nonneg _) hD
  have hsum := (norm_add₃_le (a := (-a1) • (cOf f1 - cOf f2 - Cfun fb (f1 - f2)))
    (b := (ab - a1) • Cfun fb (f1 - f2))
    (c := (lam f1 - lam f2) • ((a1 * a2) • (cOf f2 - cOf fb) + (a1 * a2 - ab ^ 2) • cOf fb))).trans
    (add_le_add (add_le_add N1 N2) N3)
  have hrD : 0 ≤ r * ‖f1 - f2‖ := mul_nonneg hr0 hD
  nlinarith

end Feigenbaum
