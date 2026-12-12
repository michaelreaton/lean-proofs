import Mathlib

/-!
# A Newton–Kantorovich theorem by contraction, and a Lipschitz bound for products

`exists_zero_of_bounds`: in a Banach space, if `F (ū + h) = F ū + J h + N h` with
`‖F ū‖ ≤ Y`, `‖v - J (A v)‖ ≤ Z₀ ‖v‖`, `‖A v‖ ≤ α ‖v‖`, `N` Lipschitz with constant `K` on the
ball of radius `α r`, `N 0 = 0`, and `Y + (Z₀ + K α) r ≤ r`, `Z₀ + K α < 1`, then
`F (ū + A v) = 0` for exactly one `v` with `‖v‖ ≤ r`.

`prod4_rem_lip`: the remainder of a product of four perturbed factors after removing its
linear part is Lipschitz with constant `12 s (M + s)²` on perturbations of size `≤ s`.
-/

namespace FigureEight

open Metric

theorem exists_zero_of_bounds {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (F : Z → Z) (ub : Z) (J A : Z →L[ℝ] Z) (Nf : Z → Z)
    (hF : ∀ h, F (ub + h) = F ub + J h + Nf h) (hN0 : Nf 0 = 0)
    {Y Z0 α K r : ℝ} (hr0 : 0 ≤ r) (hα : 0 ≤ α) (hK : 0 ≤ K) (hZ0 : 0 ≤ Z0)
    (hY : ‖F ub‖ ≤ Y) (hZ : ∀ v, ‖v - J (A v)‖ ≤ Z0 * ‖v‖) (hA : ∀ v, ‖A v‖ ≤ α * ‖v‖)
    (hN : ∀ h h', ‖h‖ ≤ α * r → ‖h'‖ ≤ α * r → ‖Nf h - Nf h'‖ ≤ K * ‖h - h'‖)
    (hrad : Y + (Z0 + K * α) * r ≤ r) (hκ : Z0 + K * α < 1) :
    ∃ v, ‖v‖ ≤ r ∧ F (ub + A v) = 0 ∧
      ∀ w, ‖w‖ ≤ r → F (ub + A w) = 0 → w = v := by
  set T : Z → Z := fun v => v - F (ub + A v) with hT
  have hTform : ∀ v, T v = (v - J (A v)) - F ub - Nf (A v) := by
    intro v
    simp only [hT, hF]
    abel
  have hAr : ∀ v, ‖v‖ ≤ r → ‖A v‖ ≤ α * r := fun v hv =>
    (hA v).trans (mul_le_mul_of_nonneg_left hv hα)
  have hmaps : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [hTform]
    have h1 := hZ v
    have h2 : ‖Nf (A v)‖ ≤ K * α * r := by
      have := hN (A v) 0 (hAr v hv) (by simp; positivity)
      rw [hN0, sub_zero, sub_zero] at this
      calc ‖Nf (A v)‖ ≤ K * ‖A v‖ := this
        _ ≤ K * (α * r) := mul_le_mul_of_nonneg_left (hAr v hv) hK
        _ = K * α * r := by ring
    calc ‖v - J (A v) - F ub - Nf (A v)‖ ≤ ‖v - J (A v)‖ + ‖F ub‖ + ‖Nf (A v)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ Z0 * r + Y + K * α * r := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hv hZ0)
      _ ≤ r := by nlinarith
  have hlip : ∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖T v - T w‖ ≤ (Z0 + K * α) * ‖v - w‖ := by
    intro v w hv hw
    rw [hTform, hTform]
    have e1 : v - J (A v) - F ub - Nf (A v) - (w - J (A w) - F ub - Nf (A w)) =
        ((v - w) - J (A (v - w))) - (Nf (A v) - Nf (A w)) := by
      rw [map_sub, map_sub]
      abel
    rw [e1]
    have h3 := hN (A v) (A w) (hAr v hv) (hAr w hw)
    have h4 : ‖A v - A w‖ ≤ α * ‖v - w‖ := by rw [← map_sub]; exact hA _
    calc ‖(v - w) - J (A (v - w)) - (Nf (A v) - Nf (A w))‖
        ≤ ‖(v - w) - J (A (v - w))‖ + ‖Nf (A v) - Nf (A w)‖ := norm_sub_le _ _
      _ ≤ Z0 * ‖v - w‖ + K * (α * ‖v - w‖) := by
          gcongr
          · exact hZ _
          · exact h3.trans (mul_le_mul_of_nonneg_left h4 hK)
      _ = (Z0 + K * α) * ‖v - w‖ := by ring
  have hκ0 : 0 ≤ Z0 + K * α := by positivity
  set κ : NNReal := ⟨Z0 + K * α, hκ0⟩ with hκdef
  have hκ1 : κ < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact hκ
  have hcontr : ContractingWith κ (hmaps.restrict T _ _) := by
    refine ⟨hκ1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := mem_closedBall_zero_iff.mp x.2
    have hy := mem_closedBall_zero_iff.mp y.2
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    exact hlip x y hx hy
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (x := 0) (mem_closedBall_self hr0) (edist_ne_top _ _)
  have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
  have hzero : ∀ v, T v = v → F (ub + A v) = 0 := by
    intro v hv
    have h1 : v - F (ub + A v) = v := hv
    exact sub_eq_self.mp h1
  refine ⟨y, hyr, hzero y hfix, fun w hw hFw => ?_⟩
  have hTw : T w = w := by simp [hT, hFw]
  have hTy : T y = y := hfix
  have := hlip w y hw hyr
  rw [hTw, hTy] at this
  have hnn : 0 ≤ ‖w - y‖ := norm_nonneg _
  have h0 : ‖w - y‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Telescoping bound for a product of three factors. -/
theorem prod3_sub_le {R : Type*} [NormedCommRing R] (a1 a2 a3 x1 x2 x3 : R) {M s : ℝ}
    (hM : 0 ≤ M) (hs : 0 ≤ s)
    (h1 : ‖a1‖ ≤ M) (h2 : ‖a2‖ ≤ M) (h3 : ‖a3‖ ≤ M)
    (g1 : ‖x1 - a1‖ ≤ s) (g2 : ‖x2 - a2‖ ≤ s) (g3 : ‖x3 - a3‖ ≤ s) :
    ‖x1 * x2 * x3 - a1 * a2 * a3‖ ≤ 3 * s * (M + s) ^ 2 := by
  have hx2 : ‖x2‖ ≤ M + s := by
    calc ‖x2‖ = ‖a2 + (x2 - a2)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a2‖ + ‖x2 - a2‖ := norm_add_le _ _
      _ ≤ M + s := add_le_add h2 g2
  have hx3 : ‖x3‖ ≤ M + s := by
    calc ‖x3‖ = ‖a3 + (x3 - a3)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a3‖ + ‖x3 - a3‖ := norm_add_le _ _
      _ ≤ M + s := add_le_add h3 g3
  have e : x1 * x2 * x3 - a1 * a2 * a3 =
      (x1 - a1) * x2 * x3 + a1 * (x2 - a2) * x3 + a1 * a2 * (x3 - a3) := by ring
  rw [e]
  have t1 : ‖(x1 - a1) * x2 * x3‖ ≤ s * (M + s) * (M + s) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul g1 hx2 (norm_nonneg _) hs)) hx3
      (norm_nonneg _) (by positivity)
  have t2 : ‖a1 * (x2 - a2) * x3‖ ≤ M * s * (M + s) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 g2 (norm_nonneg _) hM)) hx3
      (norm_nonneg _) (by positivity)
  have t3 : ‖a1 * a2 * (x3 - a3)‖ ≤ M * M * s := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hM)) g3
      (norm_nonneg _) (by positivity)
  calc ‖(x1 - a1) * x2 * x3 + a1 * (x2 - a2) * x3 + a1 * a2 * (x3 - a3)‖
      ≤ ‖(x1 - a1) * x2 * x3‖ + ‖a1 * (x2 - a2) * x3‖ + ‖a1 * a2 * (x3 - a3)‖ :=
        norm_add₃_le
    _ ≤ s * (M + s) * (M + s) + M * s * (M + s) + M * M * s := by gcongr
    _ ≤ 3 * s * (M + s) ^ 2 := by nlinarith [mul_nonneg hM hs, mul_nonneg hs hs]

/-- The nonlinear remainder of a product of four perturbed factors. -/
def rem4 {R : Type*} [CommRing R] (a1 a2 a3 a4 p1 p2 p3 p4 : R) : R :=
  (a1 + p1) * (a2 + p2) * (a3 + p3) * (a4 + p4) - a1 * a2 * a3 * a4 -
    (p1 * (a2 * a3 * a4) + p2 * (a1 * a3 * a4) + p3 * (a1 * a2 * a4) + p4 * (a1 * a2 * a3))

theorem rem4_zero {R : Type*} [CommRing R] (a1 a2 a3 a4 : R) :
    rem4 a1 a2 a3 a4 0 0 0 0 = 0 := by
  unfold rem4; ring

theorem rem4_lip {R : Type*} [NormedCommRing R] (a1 a2 a3 a4 p1 p2 p3 p4 q1 q2 q3 q4 : R)
    {M s d : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (h1 : ‖a1‖ ≤ M) (h2 : ‖a2‖ ≤ M) (h3 : ‖a3‖ ≤ M) (h4 : ‖a4‖ ≤ M)
    (_hp1 : ‖p1‖ ≤ s) (hp2 : ‖p2‖ ≤ s) (hp3 : ‖p3‖ ≤ s) (hp4 : ‖p4‖ ≤ s)
    (hq1 : ‖q1‖ ≤ s) (hq2 : ‖q2‖ ≤ s) (hq3 : ‖q3‖ ≤ s) (_hq4 : ‖q4‖ ≤ s)
    (d1 : ‖p1 - q1‖ ≤ d) (d2 : ‖p2 - q2‖ ≤ d) (d3 : ‖p3 - q3‖ ≤ d) (d4 : ‖p4 - q4‖ ≤ d) :
    ‖rem4 a1 a2 a3 a4 p1 p2 p3 p4 - rem4 a1 a2 a3 a4 q1 q2 q3 q4‖ ≤
      12 * s * (M + s) ^ 2 * d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans d1
  have e : rem4 a1 a2 a3 a4 p1 p2 p3 p4 - rem4 a1 a2 a3 a4 q1 q2 q3 q4 =
      (p1 - q1) * ((a2 + p2) * (a3 + p3) * (a4 + p4) - a2 * a3 * a4) +
      (p2 - q2) * ((a1 + q1) * (a3 + p3) * (a4 + p4) - a1 * a3 * a4) +
      (p3 - q3) * ((a1 + q1) * (a2 + q2) * (a4 + p4) - a1 * a2 * a4) +
      (p4 - q4) * ((a1 + q1) * (a2 + q2) * (a3 + q3) - a1 * a2 * a3) := by
    unfold rem4; ring
  rw [e]
  have g : ∀ (a p : R), ‖p‖ ≤ s → ‖(a + p) - a‖ ≤ s := fun a p hp => by rwa [add_sub_cancel_left]
  have b1 := prod3_sub_le a2 a3 a4 (a2 + p2) (a3 + p3) (a4 + p4) hM hs h2 h3 h4
    (g _ _ hp2) (g _ _ hp3) (g _ _ hp4)
  have b2 := prod3_sub_le a1 a3 a4 (a1 + q1) (a3 + p3) (a4 + p4) hM hs h1 h3 h4
    (g _ _ hq1) (g _ _ hp3) (g _ _ hp4)
  have b3 := prod3_sub_le a1 a2 a4 (a1 + q1) (a2 + q2) (a4 + p4) hM hs h1 h2 h4
    (g _ _ hq1) (g _ _ hq2) (g _ _ hp4)
  have b4 := prod3_sub_le a1 a2 a3 (a1 + q1) (a2 + q2) (a3 + q3) hM hs h1 h2 h3
    (g _ _ hq1) (g _ _ hq2) (g _ _ hq3)
  set B := 3 * s * (M + s) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have t : ∀ (u w : R), ‖u‖ ≤ d → ‖w‖ ≤ B → ‖u * w‖ ≤ d * B := fun u w hu hw =>
    (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) hd)
  calc _ ≤ ‖(p1 - q1) * ((a2 + p2) * (a3 + p3) * (a4 + p4) - a2 * a3 * a4)‖ +
        ‖(p2 - q2) * ((a1 + q1) * (a3 + p3) * (a4 + p4) - a1 * a3 * a4)‖ +
        ‖(p3 - q3) * ((a1 + q1) * (a2 + q2) * (a4 + p4) - a1 * a2 * a4)‖ +
        ‖(p4 - q4) * ((a1 + q1) * (a2 + q2) * (a3 + q3) - a1 * a2 * a3)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add₃_le
    _ ≤ d * B + d * B + d * B + d * B := by
        gcongr
        · exact t _ _ d1 b1
        · exact t _ _ d2 b2
        · exact t _ _ d3 b3
        · exact t _ _ d4 b4
    _ = 12 * s * (M + s) ^ 2 * d := by rw [hB]; ring

end FigureEight
