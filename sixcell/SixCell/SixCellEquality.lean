import SixCell.SixCell

/-!
# Equality forces the permitted inner products

A smooth bump supported away from all distances of the proposed minimum
can be subtracted with a sufficiently small positive coefficient. Only
finitely many strict inequalities need to be protected on its compact support.
-/

open Set Filter Topology Metric
noncomputable section
namespace SixCell

def Strict (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioc 0 4) ∧ ∀ k : ℕ, ∀ r ∈ Ioo (0 : ℝ) 4,
    DifferentiableAt ℝ (iteratedDeriv k f) r ∧ 0 < jet f k r

def Strict15 (f : ℝ → ℝ) : Prop :=
  Alternating 15 f ∧ ∀ k ≤ 15, ∀ r ∈ Ioo (0 : ℝ) 4, 0 < jet f k r

theorem Strict.finite {f : ℝ → ℝ} (hf : Strict f) : Strict15 f :=
  ⟨⟨hf.1, fun k _ r h => ⟨(hf.2 k r h).1.continuousAt, (hf.2 k r h).2.le⟩,
    fun k _ r h => (hf.2 k r h).1⟩, fun k _ r h => (hf.2 k r h).2⟩

lemma perturb {f : ℝ → ℝ} (hf : Strict15 f) {c : ℝ} (g : ContDiffBump c)
    (hs : closedBall c g.rOut ⊆ Ioo 0 4) :
    ∃ ε : ℝ, 0 < ε ∧ Alternating 15 (fun r => f r - ε * g r) := by
  have gd (k : ℕ) : Differentiable ℝ (iteratedDeriv k g) :=
    (contDiff_nat_iff_iteratedDeriv.mp (g.contDiff (n := ↑(k+1)))).2 k (by omega)
  have bound (k : Fin 16) : ∃ a : ℝ, 0 < a ∧
      ∀ r ∈ closedBall c g.rOut, a ≤ jet f k r / (|jet g k r| + 1) := by
    apply (isCompact_closedBall c g.rOut).exists_forall_le'
    · intro r hr
      have m := (hf.1.2.1 k (by omega) r (hs hr)).1
      have n := (gd k r).continuousAt
      unfold jet
      exact ((continuousAt_const.mul m).div
        ((continuousAt_const.mul n).abs.add continuousAt_const) (ne_of_gt (show 0 < |jet g k r| + 1 by positivity))).continuousWithinAt
    · exact fun r hr => div_pos (hf.2 k (by omega) r (hs hr)) (by positivity)
  choose a ha hb using bound
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let ε := a j
  have he : 0 < ε := ha j
  have id (k : ℕ) (hk : k ≤ 15) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 4) :
      iteratedDeriv k (fun t => f t - ε * g t) r =
      iteratedDeriv k f r - ε * iteratedDeriv k g r := by
    induction k generalizing r with
    | zero => simp
    | succ k ih =>
      have eq : iteratedDeriv k (fun t => f t - ε * g t) =ᶠ[𝓝 r]
          fun t => iteratedDeriv k f t - ε * iteratedDeriv k g t :=
        mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun t ht => ih (by omega) t ht)
      rw [iteratedDeriv_succ, eq.deriv_eq, iteratedDeriv_succ, iteratedDeriv_succ]
      exact ((hf.1.2.2 k (by omega) r hr).hasDerivAt.sub ((gd k r).hasDerivAt.const_mul ε)).deriv
  have localEq (k : ℕ) (hk : k ≤ 15) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 4) :
      iteratedDeriv k (fun t => f t - ε * g t) =ᶠ[𝓝 r]
        fun t => iteratedDeriv k f t - ε * iteratedDeriv k g t :=
    mem_of_superset (isOpen_Ioo.mem_nhds hr) fun t ht => id k hk t ht
  refine ⟨ε, he, hf.1.1.sub (continuousOn_const.mul g.continuous.continuousOn),
    fun k hk r hr => ⟨?_, ?_⟩, fun k hk r hr => ?_⟩
  · exact ((hf.1.2.1 k hk r hr).1.sub
      (continuousAt_const.mul (gd k r).continuousAt)).congr (localEq k hk r hr).symm
  case refine_3 =>
    exact ((hf.1.2.2 k hk r hr).sub ((gd k r).const_mul ε)).congr_of_eventuallyEq
      (localEq k hk.le r hr)
  rw [id k hk r hr, mul_sub, mul_left_comm _ ε]
  change 0 ≤ jet f k r - ε * jet g k r
  by_cases h : r ∈ closedBall c g.rOut
  · let i : Fin 16 := ⟨k, by omega⟩
    have u := le_trans (hj i (Finset.mem_univ _)) (hb i r h)
    have v : ε * (|jet g k r| + 1) ≤ jet f k r := (le_div_iff₀ (by positivity)).mp u
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
      (by linarith [le_abs_self (jet g k r)] : jet g k r ≤ |jet g k r| + 1) he.le).trans v)
  · have z : (g : ℝ → ℝ) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      exact g.zero_of_le_dist (le_of_not_ge hy)
    have e : jet g k r = 0 := by simp only [jet, z.iteratedDeriv_eq, iteratedDeriv_const, ite_self, mul_zero]
    rw [e, mul_zero, sub_zero]
    exact (hf.2 k hk r hr).le

lemma equality_roots15 {f : ℝ → ℝ} (hf : Strict15 f) {x : Cloud} (hx : OnSphere x)
    (he : energy f x = energy f vertices) {q : PairIdx} (hq : q ∈ pairs) :
    errorFactor (arg x q) = 0 := by
  by_contra bad
  let c := 2 - arg x q
  have hc : c ∈ Ioo (0:ℝ) 4 := by
    obtain ⟨l,u⟩ := arg_mem hx hq
    have h : -2 < arg x q := l.lt_of_ne (by
      intro e
      apply bad
      rw [← e]
      norm_num [errorFactor])
    exact ⟨by unfold c; linarith, by unfold c; linarith⟩
  have hset : {r | errorFactor (2-r) ≠ 0} ∈ 𝓝 c := by
    apply (show IsOpen {r | errorFactor (2-r) ≠ 0} from
      isOpen_ne_fun (by unfold errorFactor; fun_prop) continuous_const).mem_nhds
    simpa [c] using bad
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hc) hset)
  let g : ContDiffBump c := ⟨d/2,d,by linarith,by linarith⟩
  obtain ⟨ε,heps,hε⟩ := perturb hf g (fun r hr => (hs hr).1)
  have h0 : total vertices errorFactor = 0 := by
    simpa using vanishes (fun _ => 1)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := pairs)
    (f := fun p => errorFactor (arg vertices p))
    (fun p hp => factor_nonneg (arg_mem vertices_onSphere hp).1)).mp h0
  have vg : total vertices (fun t => g (2-t)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply g.zero_of_le_dist
    by_contra! h
    have e : errorFactor (2-(2-arg vertices p)) ≠ 0 := (hs (mem_closedBall.mpr h.le)).2
    simp [hz p hp] at e
  have xg : 0 < total x (fun t => g (2-t)) := by
    apply Finset.sum_pos' (fun _ _ => g.nonneg)
    exact ⟨q,hq, show 0 < g c by rw [g.eventuallyEq_one.eq_of_nhds]; exact zero_lt_one⟩
  have low := finite_order_minimum _ hε x hx
  rw [← total_energy hx, ← total_energy vertices_onSphere] at he
  rw [← total_energy hx, ← total_energy vertices_onSphere] at low
  have sub (y : Cloud) : total y (fun t => f (2-t) - ε*g (2-t)) =
      total y (fun t => f (2-t)) - ε * total y (fun t => g (2-t)) := by
    simp only [total, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [sub, sub, he, vg] at low
  linarith [mul_pos heps xg]

lemma equality_roots {f : ℝ → ℝ} (hf : Strict f) {x : Cloud} (hx : OnSphere x)
    (he : energy f x = energy f vertices) {q : PairIdx} (hq : q ∈ pairs) :
    errorFactor (arg x q) = 0 := equality_roots15 hf.finite hx he hq

end SixCell
