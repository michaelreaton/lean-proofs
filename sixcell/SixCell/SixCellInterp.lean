import SixCell.SixCellBasic

/-!
# An integral Newton argument for finite energy comparisons

At a node a, write g(t) = g(a) + (t-a) ∫₀¹ g'(a+u(t-a)) du.
Push the finite energy comparison under the integral and repeat on
the derivative with an affine change of variable. This allows repeated
nodes and avoids differentiating divided differences at the nodes.
-/
noncomputable section
namespace SixCell
open Set Finset MeasureTheory
open scoped Interval

def domain := Ico (-2 : ℝ) 2

lemma segment {a t u : ℝ} (ha : a ∈ domain) (ht : t ∈ domain) (hu : u ∈ Icc (0:ℝ) 1) :
    a + u * (t-a) ∈ domain := by
  obtain ⟨a₁,a₂⟩ := ha
  obtain ⟨t₁,t₂⟩ := ht
  obtain ⟨u₁,u₂⟩ := hu
  constructor
  · nlinarith
  · rcases lt_or_ge u 1 with h|h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr a₂)]
    · rw [le_antisymm u₂ h]; linarith

/-- Only finitely many alternating signs are required. -/
def Alternating (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioc 0 4) ∧
  (∀ k ≤ n, ∀ r ∈ Ioo (0 : ℝ) 4,
    ContinuousAt (iteratedDeriv k f) r ∧ 0 ≤ (-1 : ℝ)^k * iteratedDeriv k f r) ∧
  ∀ k < n, ∀ r ∈ Ioo (0 : ℝ) 4, DifferentiableAt ℝ (iteratedDeriv k f) r

def jet (f : ℝ → ℝ) (k : ℕ) (r : ℝ) := (-1 : ℝ)^k * iteratedDeriv k f r

def Pass (n : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ {m k : ℕ} {f : ℝ → ℝ}, Alternating m f → k + n ≤ m →
  ∀ (w : ℝ → ℝ) (b : ℝ), 0 ≤ b → MapsTo w domain (Ioo 0 4) →
    (∀ r, HasDerivAt w (-b) r) → Good (fun t => p t * jet f k (w t))

lemma Pass.last {p : ℝ → ℝ} (hp : ∀ t ∈ domain, 0 ≤ p t)
    (hv : total vertices p = 0) : Pass 0 p := by
  intro m k f hf hk w b hb hw _ x hx
  have h0 : ∀ q ∈ pairs, p (arg vertices q) = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := pairs) (fun q hq => hp _ (arg_mem vertices_onSphere hq))).mp hv
  unfold gap total
  rw [sum_eq_zero (s := pairs) (f := fun q =>
    p (arg vertices q) * jet f k (w (arg vertices q))) (by
      intro q hq
      rw [h0 q hq, zero_mul]), sub_zero]
  exact sum_nonneg fun q hq => mul_nonneg (hp _ (arg_mem hx hq))
    (hf.2.1 k hk _ (hw (arg_mem hx hq))).2

private lemma integral_total {x : Cloud} (hx : OnSphere x) (p : ℝ → ℝ)
    (a : ℝ) (ha : a ∈ domain) {m k : ℕ} {f : ℝ → ℝ} (hf : Alternating m f)
    (hk : k < m) (w : ℝ → ℝ) (b : ℝ) (hw : MapsTo w domain (Ioo 0 4))
    (dw : ∀ r, HasDerivAt w (-b) r) :
    let F := fun u => total x (fun t => (p t * (t-a)) * jet f (k+1) (w (a+u*(t-a))))
    IntervalIntegrable F volume 0 1 ∧
    b * (∫ u in (0:ℝ)..1, F u) =
      total x (fun t => p t * jet f k (w t)) - total x p * jet f k (w a) := by
  have cont (t : ℝ) (ht : t ∈ domain) :
      ContinuousOn (fun u => jet f (k+1) (w (a+u*(t-a)))) (uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    have c := (hf.2.1 (k+1) hk _ (hw (segment ha ht hu))).1
    have cm : ContinuousAt (fun v : ℝ => w (a+v*(t-a))) u :=
      ((dw _).continuousAt.comp (f := fun v => a+v*(t-a)) (x := u) (by fun_prop))
    exact (continuousAt_const.mul (c.comp (f := fun v => w (a+v*(t-a))) (x := u) cm)).continuousWithinAt
  have integ (q : PairIdx) (hq : q ∈ pairs) : IntervalIntegrable (fun u =>
      p (arg x q) * (arg x q-a) * jet f (k+1) (w (a+u*(arg x q-a)))) volume 0 1 :=
    (continuousOn_const.mul (cont _ (arg_mem hx hq))).intervalIntegrable
  dsimp only [total]
  constructor
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_finsetSum _ fun q hq => continuousOn_const.mul (cont _ (arg_mem hx hq))
  rw [intervalIntegral.integral_finsetSum integ, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  set t := arg x q
  have ht := arg_mem hx hq
  have deriv (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => jet f k (w (a+v*(t-a))))
        (b * (t-a) * jet f (k+1) (w (a+u*(t-a)))) u := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h := (hf.2.2 k hk _ (hw (segment ha ht hu))).hasDerivAt
    have hw' : HasDerivAt (fun v => w (a+v*(t-a))) (-b * (1 * (t-a))) u :=
      (dw _).comp u (((hasDerivAt_id' u).mul_const (t-a)).const_add a)
    have r := (h.comp u hw').const_mul ((-1:ℝ)^k)
    unfold jet
    rw [iteratedDeriv_succ, pow_succ]
    convert r using 1 <;> first | rfl | (dsimp only [t]; ring)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((continuousOn_const.mul (cont t ht)).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at eq ⊢
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at eq
  linear_combination p t * eq

lemma Pass.step {n : ℕ} {p : ℝ → ℝ} (a : ℝ) (ha : a ∈ domain)
    (base : Good p) (next : Pass n (fun t => p t * (t-a))) : Pass (n+1) p := by
  intro m k f hf hk w b hb hw dw x hx
  let F := fun (y : Cloud) (u : ℝ) =>
    total y (fun t => (p t * (t-a)) * jet f (k+1) (w (a+u*(t-a))))
  obtain ⟨ix,ex⟩ := integral_total hx p a ha hf (k := k) (by omega) w b hw dw
  obtain ⟨iv,ev⟩ := integral_total vertices_onSphere p a ha hf (k := k) (by omega) w b hw dw
  have ih : 0 ≤ ∫ u in (0:ℝ)..1, F x u - F vertices u := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro u hu
    refine next hf (k := k+1) (by omega) (fun t => w (a+u*(t-a))) (b*u)
      (mul_nonneg hb hu.1) (fun _ ht => hw (segment ha ht hu)) ?_ x hx
    intro r
    convert (dw _).comp r ((((hasDerivAt_id' r).sub_const a).const_mul u).const_add a)
      using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_sub ix iv] at ih
  have s := mul_nonneg hb ih
  rw [mul_sub, ex, ev] at s
  have r := mul_nonneg (base x hx) (show 0 ≤ jet f k (w a) from
    (hf.2.1 k (by omega) _ (hw ha)).2)
  unfold gap at r ⊢
  linarith

open Filter Topology

theorem Pass.finish {n : ℕ} (h : Pass n (fun _ => 1)) {f : ℝ → ℝ}
    (hf : Alternating n f) (x : Cloud) (hx : OnSphere x) :
    energy f vertices ≤ energy f x := by
  let E := fun y : Cloud => fun b : ℝ => total y (fun t => f (b*(2-t)))
  have lim (y : Cloud) (hy : OnSphere y) :
      Tendsto (E y) (𝓝[<] (1:ℝ)) (𝓝 (energy f y)) := by
    rw [← total_energy hy]
    refine tendsto_finsetSum _ fun q hq => ?_
    have ht := arg_mem hy hq
    apply (hf.1 _ (show 2 - arg y q ∈ Ioc (0 : ℝ) 4 from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Iio (1:ℝ)) (tendsto_id.mul_const (2 - arg y q)) : Tendsto
          (fun b : ℝ => b*(2-arg y q)) (𝓝[<] 1) (𝓝 (1*(2-arg y q))))
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with b hb
      exact ⟨mul_pos hb.1 (by linarith [ht.2]), by nlinarith [ht.1, ht.2, hb.1, hb.2]⟩
  refine le_of_tendsto_of_tendsto (lim vertices vertices_onSphere) (lim x hx) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with b hb
  have z := h hf (k := 0) (by omega) (fun t => b*(2-t)) b hb.1.le
    (by
      intro t ht
      constructor
      · exact mul_pos hb.1 (by linarith [ht.2])
      · nlinarith [ht.1, ht.2, hb.1, hb.2])
    (fun r => by simpa using (((hasDerivAt_id' r).const_sub 2).const_mul b)) x hx
  simpa only [E, gap, jet, iteratedDeriv_zero, pow_zero, one_mul, sub_nonneg] using z

end SixCell
