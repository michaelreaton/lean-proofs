module

public import MertensDisproof.MertensDisproofZetaTM

@[expose] public section

/-!
# From a polynomial enclosure to statements about zeros

Let `f` be holomorphic near the closed unit disc and within `E` of a polynomial `p` there.
* `zero_free_of_enclosure`: `f` has no zero in a small disc where `|p|` is large;
* `injOn_of_deriv_approx`: `f` is injective on a disc where `f'` stays close to a constant;
* `exists_zero_of_deriv_approx`: such an `f` has a zero near `0` when `f 0` is small;
* `zeta_reflect`: zeros of zeta in the critical strip are symmetric about the critical line.
-/

namespace MertensDisproof

open Complex Metric Set

/-- First derivative of the polynomial with coefficients `cs`. -/
noncomputable def pd1 (cs : List GI) (v : ℂ) : ℂ := (pev3 (cs.map gz) v).2.1

/-- Second derivative of the polynomial with coefficients `cs`. -/
noncomputable def pd2 (cs : List GI) (v : ℂ) : ℂ := (pev3 (cs.map gz) v).2.2

theorem hasDerivAt_gpev (cs : List GI) (v : ℂ) : HasDerivAt (gpev cs) (pd1 cs v) v :=
  hasDerivAt_pev _ v

theorem hasDerivAt_pd1 (cs : List GI) (v : ℂ) : HasDerivAt (pd1 cs) (pd2 cs v) v :=
  hasDerivAt_pev3 _ v

theorem pd1_sub_le {a b : ℕ} (hb : 0 < b) (cs : List GI) {x y : ℂ} (hx : ‖x‖ ≤ (a : ℝ) / b)
    (hy : ‖y‖ ≤ (a : ℝ) / b) :
    ‖pd1 cs y - pd1 cs x‖ ≤ ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℂ) ((a : ℝ) / b))
    (fun w _ => (hasDerivAt_pd1 cs w).differentiableAt) (fun w hw => ?_) (convex_closedBall _ _)
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  rw [(hasDerivAt_pd1 cs w).deriv]
  exact (maj3_sound hb cs (mem_closedBall_zero_iff.mp hw)).2.2

theorem gpev_sub_lin_le {a b : ℕ} (hb : 0 < b) (cs : List GI) {x y : ℂ}
    (hx : ‖x‖ ≤ (a : ℝ) / b) (hy : ‖y‖ ≤ (a : ℝ) / b) :
    ‖gpev cs y - gpev cs x - pd1 cs x * (y - x)‖ ≤
      ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖ * ‖y - x‖ := by
  have hd : ∀ w : ℂ, HasDerivAt (fun w => gpev cs w - pd1 cs x * w) (pd1 cs w - pd1 cs x) w := by
    intro w
    have h := (hasDerivAt_gpev cs w).sub ((hasDerivAt_id' w).const_mul (pd1 cs x))
    exact h.congr_deriv (by ring)
  have key := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun w => gpev cs w - pd1 cs x * w) (C := ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖)
    (s := closedBall (0 : ℂ) ((a : ℝ) / b) ∩ closedBall x ‖y - x‖) (x := x) (y := y)
    (fun w _ => (hd w).differentiableAt) (fun w hw => ?_)
    ((convex_closedBall _ _).inter (convex_closedBall _ _))
    ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_self (norm_nonneg _)⟩
    ⟨mem_closedBall_zero_iff.mpr hy, by rw [mem_closedBall, dist_eq_norm]⟩
  · have e : gpev cs y - gpev cs x - pd1 cs x * (y - x) =
        (gpev cs y - pd1 cs x * y) - (gpev cs x - pd1 cs x * x) := by ring
    rw [e]; exact key
  · rw [(hd w).deriv]
    have h1 := pd1_sub_le hb cs hx (mem_closedBall_zero_iff.mp hw.1)
    have h2 : ‖w - x‖ ≤ ‖y - x‖ := by
      have := hw.2; rwa [mem_closedBall, dist_eq_norm] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- Cauchy's estimate for the derivative of `f - p`. -/
theorem deriv_sub_pd1_le {f : ℂ → ℂ} {cs : List GI} {E : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) {v : ℂ} (hv : ‖v‖ < 1) :
    ‖deriv f v - pd1 cs v‖ ≤ (E : ℝ) / (1 - ‖v‖) := by
  have hr : 0 < 1 - ‖v‖ := by linarith
  have hsub : ∀ z ∈ closedBall v (1 - ‖v‖), ‖z‖ ≤ 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
      have := norm_add_le (z - v) v
      rwa [sub_add_cancel] at this
    linarith
  have hgd : ∀ z ∈ closedBall v (1 - ‖v‖),
      DifferentiableAt ℂ (fun w => f w - gpev cs w) z := fun z hz =>
    (hf z (hsub z hz)).sub (hasDerivAt_gpev cs z).differentiableAt
  have hcl : DiffContOnCl ℂ (fun w => f w - gpev cs w) (ball v (1 - ‖v‖)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball v hr.ne']
    exact fun z hz => (hgd z hz).differentiableWithinAt
  have hC : ∀ z ∈ sphere v (1 - ‖v‖), ‖f z - gpev cs z‖ ≤ (E : ℝ) := fun z hz =>
    hT z (hsub z (sphere_subset_closedBall hz))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hcl hC
  have hd : deriv (fun w => f w - gpev cs w) v = deriv f v - pd1 cs v :=
    ((hf v hv.le).hasDerivAt.sub (hasDerivAt_gpev cs v)).deriv
  rwa [hd] at h

/-- On the disc of radius `a / b < 1` the derivative of `f` is close to `p' g`. -/
theorem deriv_approx {f : ℂ → ℂ} {cs : List GI} {E : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) {a b : ℕ} (hab : a < b)
    {g v : ℂ} (hg : ‖g‖ ≤ (a : ℝ) / b) (hv : ‖v‖ ≤ (a : ℝ) / b) :
    ‖deriv f v - pd1 cs g‖ ≤ (E : ℝ) * b / ((b : ℝ) - a) + ((maj3 a b cs).2.2 : ℝ) * ‖v - g‖ := by
  have hb : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  have hv1 : ‖v‖ < 1 := lt_of_le_of_lt hv ((div_lt_one hbr).mpr habr)
  have h1 := deriv_sub_pd1_le hf hT hv1
  have h2 := pd1_sub_le hb cs hg hv
  have h3 : (E : ℝ) / (1 - ‖v‖) ≤ (E : ℝ) * b / ((b : ℝ) - a) := by
    have e : (E : ℝ) * b / ((b : ℝ) - a) = (E : ℝ) / (1 - (a : ℝ) / b) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    · rw [sub_pos, div_lt_one hbr]; exact habr
    · linarith
  have e : deriv f v - pd1 cs g = (deriv f v - pd1 cs v) + (pd1 cs v - pd1 cs g) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- No zero in a disc on which the enclosing polynomial stays away from `0`. -/
theorem zero_free_of_enclosure {f : ℂ → ℂ} {cs : List GI} {E : ℕ} (hT : TM cs E f) {a b : ℕ}
    (hb : 0 < b) (hab : a ≤ b) {m v : ℂ} (hm : ‖m‖ ≤ (a : ℝ) / b) (hv : ‖v‖ ≤ (a : ℝ) / b)
    {h : ℝ} (hvm : ‖v - m‖ ≤ h)
    (hpos : (E : ℝ) + ‖pd1 cs m‖ * h + ((maj3 a b cs).2.2 : ℝ) * h * h < ‖gpev cs m‖) :
    f v ≠ 0 := by
  intro h0
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hv1 : ‖v‖ ≤ 1 := hv.trans ((div_le_one hbr).mpr (by exact_mod_cast hab))
  have h1 := hT v hv1
  rw [h0, zero_sub, norm_neg] at h1
  have h2 := gpev_sub_lin_le hb cs hm hv
  have hh : 0 ≤ h := (norm_nonneg _).trans hvm
  have hB : (0 : ℝ) ≤ ((maj3 a b cs).2.2 : ℝ) := Nat.cast_nonneg _
  have h3 : ‖gpev cs m‖ ≤ ‖gpev cs v‖ + ‖pd1 cs m‖ * h + ((maj3 a b cs).2.2 : ℝ) * h * h := by
    have e : gpev cs m = gpev cs v - pd1 cs m * (v - m) -
        (gpev cs v - gpev cs m - pd1 cs m * (v - m)) := by ring
    have k1 : ‖pd1 cs m * (v - m)‖ ≤ ‖pd1 cs m‖ * h := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hvm (norm_nonneg _)
    have k2 : ((maj3 a b cs).2.2 : ℝ) * ‖v - m‖ * ‖v - m‖ ≤ ((maj3 a b cs).2.2 : ℝ) * h * h := by
      have := mul_le_mul hvm hvm (norm_nonneg _) hh
      nlinarith
    calc ‖gpev cs m‖ = ‖gpev cs v - pd1 cs m * (v - m) -
          (gpev cs v - gpev cs m - pd1 cs m * (v - m))‖ := by rw [← e]
      _ ≤ ‖gpev cs v - pd1 cs m * (v - m)‖ +
          ‖gpev cs v - gpev cs m - pd1 cs m * (v - m)‖ := norm_sub_le _ _
      _ ≤ ‖gpev cs v‖ + ‖pd1 cs m * (v - m)‖ +
          ‖gpev cs v - gpev cs m - pd1 cs m * (v - m)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  linarith

/-- A function whose derivative stays within `κ < ‖c‖` of `c` on a disc is injective there. -/
theorem lip_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ : ℝ} {g : ℂ} {η : ℝ}
    (hf : ∀ v ∈ closedBall g η, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall g η, ‖deriv f v - c‖ ≤ κ) {x y : ℂ} (hx : x ∈ closedBall g η)
    (hy : y ∈ closedBall g η) : ‖(f y - c * y) - (f x - c * x)‖ ≤ κ * ‖y - x‖ := by
  have hdd : ∀ w ∈ closedBall g η, HasDerivAt (fun w => f w - c * w) (deriv f w - c) w := by
    intro w hw
    have h := (hf w hw).hasDerivAt.sub ((hasDerivAt_id' w).const_mul c)
    exact h.congr_deriv (by ring)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => f w - c * w)
    (fun w hw => (hdd w hw).differentiableAt) (fun w hw => ?_) (convex_closedBall g η) hx hy
  rw [(hdd w hw).deriv]; exact hd w hw

theorem injOn_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ : ℝ} {g : ℂ} {η : ℝ}
    (hf : ∀ v ∈ closedBall g η, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall g η, ‖deriv f v - c‖ ≤ κ) (hκ : κ < ‖c‖) :
    InjOn f (closedBall g η) := by
  intro x hx y hy hxy
  by_contra hne
  have h := lip_of_deriv_approx hf hd hx hy
  have e : (f y - c * y) - (f x - c * x) = -(c * (y - x)) := by rw [hxy]; ring
  rw [e, norm_neg, norm_mul] at h
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have : ‖c‖ ≤ κ := le_of_mul_le_mul_right h hpos
  linarith

/-- Banach's fixed point theorem for the Newton-like map `v ↦ v - f v / c`. -/
theorem exists_zero_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ v ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall (0 : ℂ) r, ‖deriv f v - c‖ ≤ κ) (hκ : κ < ‖c‖)
    (h0 : ‖f 0‖ ≤ (‖c‖ - κ) * r) :
    ∃ v ∈ closedBall (0 : ℂ) r, f v = 0 ∧ ‖v‖ * (‖c‖ - κ) ≤ ‖f 0‖ := by
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hd 0 h0mem)
  have hcpos : 0 < ‖c‖ := lt_of_le_of_lt hκ0 hκ
  have hc : c ≠ 0 := norm_pos_iff.mp hcpos
  have hlip : ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖(f y - c * y) - (f x - c * x)‖ ≤ κ * ‖y - x‖ := fun x hx y hy =>
    lip_of_deriv_approx hf hd hx hy
  have hTlip : ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖(y - f y / c) - (x - f x / c)‖ ≤ κ / ‖c‖ * ‖y - x‖ := by
    intro x hx y hy
    have e : (y - f y / c) - (x - f x / c) = -((f y - c * y) - (f x - c * x)) / c := by
      field_simp; ring
    rw [e, norm_div, norm_neg, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlip x hx y hy) hcpos.le
  have hmaps : MapsTo (fun v => v - f v / c) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    have h1 := hTlip 0 h0mem v (mem_closedBall_zero_iff.mpr hv)
    rw [sub_zero, zero_sub] at h1
    have h2 : ‖-(f 0 / c)‖ ≤ (‖c‖ - κ) * r / ‖c‖ := by
      rw [norm_neg, norm_div]; exact div_le_div_of_nonneg_right h0 hcpos.le
    have e : v - f v / c = ((v - f v / c) - -(f 0 / c)) + -(f 0 / c) := by ring
    have h3 : κ / ‖c‖ * ‖v‖ ≤ κ / ‖c‖ * r :=
      mul_le_mul_of_nonneg_left hv (div_nonneg hκ0 hcpos.le)
    have h4 : κ / ‖c‖ * r + (‖c‖ - κ) * r / ‖c‖ = r := by field_simp; ring
    calc ‖v - f v / c‖ = ‖((v - f v / c) - -(f 0 / c)) + -(f 0 / c)‖ := by rw [← e]
      _ ≤ ‖(v - f v / c) - -(f 0 / c)‖ + ‖-(f 0 / c)‖ := norm_add_le _ _
      _ ≤ κ / ‖c‖ * r + (‖c‖ - κ) * r / ‖c‖ := by linarith
      _ = r := h4
  have hK : (κ / ‖c‖) < 1 := (div_lt_one hcpos).mpr hκ
  have hcontr : ContractingWith ⟨κ / ‖c‖, div_nonneg hκ0 hcpos.le⟩
      (hmaps.restrict (fun v => v - f v / c) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r)) := by
    refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, ← norm_neg, neg_sub, ← norm_neg ((x : ℂ) - y), neg_sub]
    exact hTlip x.1 x.2 y.1 y.2
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    h0mem (edist_ne_top _ _)
  have hfy : f y = 0 := by
    have h1 : y - f y / c = y := hfix
    have h2 : f y / c = 0 := by linear_combination -h1
    rcases div_eq_zero_iff.mp h2 with h | h
    · exact h
    · exact absurd h hc
  refine ⟨y, hy, hfy, ?_⟩
  have h5 := hlip 0 h0mem y hy
  rw [hfy, mul_zero, sub_zero, sub_zero, zero_sub] at h5
  have h6 : ‖c‖ * ‖y‖ - ‖f 0‖ ≤ ‖-(c * y) - f 0‖ := by
    have := norm_sub_norm_le (-(c * y)) (f 0)
    rwa [norm_neg, norm_mul] at this
  nlinarith

/-- Zeros of zeta in the critical strip are symmetric about the critical line. -/
theorem zeta_reflect {s : ℂ} (h : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - (starRingEnd ℂ) s) = 0 := by
  have hc : riemannZeta ((starRingEnd ℂ) s) = 0 := by rw [riemannZeta_conj, h, map_zero]
  have hn : ∀ n : ℕ, (starRingEnd ℂ) s ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    rw [Complex.conj_re, Complex.neg_re, Complex.natCast_re] at this
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1' : (starRingEnd ℂ) s ≠ 1 := by
    intro h1'
    have := congrArg Complex.re h1'
    rw [Complex.conj_re, Complex.one_re] at this
    linarith
  rw [riemannZeta_one_sub hn h1', hc, mul_zero]

/-! ### The function `v ↦ ζ(s₀ + i v / R)` -/

theorem sv_reflect (Tn Td R : ℕ) (v : ℂ) :
    1 - (starRingEnd ℂ) (sv (cellS0 Tn Td) R v) = sv (cellS0 Tn Td) R ((starRingEnd ℂ) v) := by
  simp only [sv, cellS0, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
    map_natCast]
  ring

theorem sv_re (Tn Td R : ℕ) (v : ℂ) : (sv (cellS0 Tn Td) R v).re = 1 / 2 - v.im / R := by
  unfold sv
  rw [Complex.add_re, cellS0_re, Complex.div_natCast_re, Complex.I_mul_re]
  ring

theorem hasDerivAt_sv (s0 : ℂ) (R : ℕ) (v : ℂ) : HasDerivAt (sv s0 R) (I / (R : ℂ)) v := by
  have h := (((hasDerivAt_id' v).const_mul I).div_const (R : ℂ)).const_add s0
  have e : (fun y : ℂ => s0 + I * y / (R : ℂ)) = sv s0 R := by funext y; rfl
  rw [e] at h
  simpa using h

/-- The scaled function on the unit disc is differentiable, with the expected derivative. -/
theorem hasDerivAt_zeta_sv {s0 : ℂ} {R : ℕ} {v : ℂ} (hne : sv s0 R v ≠ 1) (D : ℕ) :
    HasDerivAt (fun w => (D : ℂ) * riemannZeta (sv s0 R w))
      ((D : ℂ) * (deriv riemannZeta (sv s0 R v) * (I / (R : ℂ)))) v := by
  have h1 := (differentiableAt_riemannZeta hne).hasDerivAt
  have h2 := h1.comp v (hasDerivAt_sv s0 R v)
  exact h2.const_mul (D : ℂ)

/-- A zero of the cell function in a disc of injectivity centred on the real axis is real. -/
theorem im_eq_zero_of_injOn {Tn Td R : ℕ} (hR : 0 < R) {g : ℂ} (hg : g.im = 0) {η : ℝ}
    (hη : 2 * (‖g‖ + η) < R)
    (hinj : InjOn (fun w => riemannZeta (sv (cellS0 Tn Td) R w)) (closedBall g η)) {v : ℂ}
    (hv : v ∈ closedBall g η) (hz : riemannZeta (sv (cellS0 Tn Td) R v) = 0) : v.im = 0 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hgc : (starRingEnd ℂ) g = g := Complex.conj_eq_iff_im.mpr hg
  have hcv : (starRingEnd ℂ) v ∈ closedBall g η := by
    rw [mem_closedBall, dist_eq_norm] at hv ⊢
    have : (starRingEnd ℂ) v - g = (starRingEnd ℂ) (v - g) := by rw [map_sub, hgc]
    rw [this, Complex.norm_conj]; exact hv
  have hvn : ‖v‖ ≤ ‖g‖ + η := by
    rw [mem_closedBall, dist_eq_norm] at hv
    have := norm_add_le (v - g) g
    rw [sub_add_cancel] at this
    linarith
  have him : |v.im| / R < 1 / 2 := by
    rw [div_lt_iff₀ hRr]
    have := Complex.abs_im_le_norm v
    linarith
  have hre := sv_re Tn Td R v
  have h0 : 0 < (sv (cellS0 Tn Td) R v).re := by
    rw [hre]
    have : v.im / R ≤ |v.im| / R := div_le_div_of_nonneg_right (le_abs_self _) hRr.le
    linarith
  have h1 : (sv (cellS0 Tn Td) R v).re < 1 := by
    rw [hre]
    have : -(|v.im| / R) ≤ v.im / R := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hRr.le
    linarith
  have hz2 := zeta_reflect hz h0 h1
  rw [sv_reflect] at hz2
  have := hinj hcv hv (by simp only; rw [hz2, hz])
  exact Complex.conj_eq_iff_im.mp this

end MertensDisproof
