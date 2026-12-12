import SixCell.SixCellRigid

/-!
# The energy theorem and inverse power laws

We give the sharp value for all inverse powers of ordinary distance.
The case s = 1 is the inverse-distance energy. The Newtonian potential
in dimension four corresponds to s = 2.
-/
noncomputable section
namespace SixCell
open Set Filter Topology

lemma Congruent.energy_eq {x y : Cloud} (h : Congruent x y)
    (hx : OnSphere x) (hy : OnSphere y) (f : ℝ → ℝ) : energy f y = energy f x := by
  obtain ⟨L,hL⟩ := h
  have a (i : Idx) : ∃ j, y j = L (x i) := by
    change L (x i) ∈ range y
    rw [← hL]
    exact ⟨i,rfl⟩
  choose p hp using a
  have inj : Function.Injective p := by
    intro i j e
    apply hx.1
    apply L.injective
    rw [← hp, ← hp, e]
  have surj : Function.Surjective p := by
    intro j
    have t : y j ∈ range (fun i => L (x i)) := by rw [hL]; exact ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := t
    exact ⟨i,hy.1 ((hp i).trans hi)⟩
  let e : Equiv.Perm Idx := Equiv.ofBijective p ⟨inj,surj⟩
  symm
  unfold energy
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [e.injective.eq_iff, show y (e i) = _ from hp i, show y (e j) = _ from hp j, L.isometry.dist_eq]

/-- Cohn and Kumar, Theorem 1.2 for the regular 600-cell. -/
theorem cohn_kumar :
    OnSphere vertices ∧
    ∀ f : ℝ → ℝ, CompletelyMonotone f → ∀ x : Cloud, OnSphere x →
      energy f vertices ≤ energy f x ∧
      (Strict f → (energy f x = energy f vertices ↔
        ∃ L : V ≃ₗᵢ[ℝ] V, Set.range (fun i => L (vertices i)) = Set.range x)) :=
  ⟨vertices_onSphere, fun f hf x hx =>
    ⟨universal_optimality.2 f hf x hx, fun hs =>
      ⟨(unique_minimum f hs x hx).2, fun h => Congruent.energy_eq h vertices_onSphere hx f⟩⟩⟩

/-- Positivity of the first fifteen alternating derivatives on the
interior, along with positivity of the potential there, suffices for
uniqueness. The derivatives need not extend to the endpoints. -/
theorem strict_finite_order (f : ℝ → ℝ) (hf : Strict15 f) (x : Cloud) (hx : OnSphere x) :
    energy f vertices ≤ energy f x ∧
      (energy f x = energy f vertices ↔ Congruent vertices x) := by
  refine ⟨finite_order_minimum f hf.1 x hx, fun h => ?_,
    fun h => h.energy_eq vertices_onSphere hx f⟩
  apply rigidity vertices_restricted
  refine ⟨hx, fun i j hij => ?_⟩
  rw [show ip x i j = arg x (i,j) from rfl]
  exact equality_roots15 hf hx h (pair_mem hij)

/-- The energy of the 600-cell in terms of its eight squared distances. -/
theorem energy_value (f : ℝ → ℝ) :
    energy f vertices = 120 * (f 4 + 30 * f 2 + 20 * (f 1 + f 3) +
      12 * (f (2-gold) + f (2+gold) + f (3-gold) + f (1+gold))) := by
  rw [← total_energy vertices_onSphere, total_vertices, shellSum]
  ring_nf

lemma power_strict (a : ℝ) (ha : 0 < a) : Strict (fun r => r ^ (-a)) := by
  have h (k : ℕ) : ∃ c : ℝ, 0 < (-1:ℝ)^k * c ∧ ∀ r : ℝ, 0 < r →
      iteratedDeriv k (fun t => t ^ (-a)) r = c * r ^ (-a-k) := by
    induction k with
    | zero => exact ⟨1,by norm_num,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc,e⟩ := ih
      refine ⟨c * (-a-k), ?_, fun r hr => ?_⟩
      · rw [pow_succ]
        have : 0 < a+(k:ℝ) := by positivity
        linarith [mul_pos hc this]
      · have eq : iteratedDeriv k (fun t => t ^ (-a)) =ᶠ[𝓝 r]
            fun t => c * t ^ (-a-k) :=
          mem_of_superset (Ioi_mem_nhds hr) fun t ht => e t ht
        rw [iteratedDeriv_succ, eq.deriv_eq,
          ((Real.hasDerivAt_rpow_const (p := -a-k) (Or.inl hr.ne')).const_mul c).deriv]
        push_cast
        ring_nf
  refine ⟨fun t ht => (Real.hasDerivAt_rpow_const (p := -a)
    (Or.inl ht.1.ne')).continuousAt.continuousWithinAt, fun k r hr => ?_⟩
  obtain ⟨c,hc,e⟩ := h k
  have eq : iteratedDeriv k (fun t => t ^ (-a)) =ᶠ[𝓝 r] fun t => c * t ^ (-a-k) :=
    mem_of_superset (Ioi_mem_nhds hr.1) fun t ht => e t ht
  refine ⟨((Real.hasDerivAt_rpow_const (p := -a-k) (Or.inl hr.1.ne')).const_mul c
    ).differentiableAt.congr_of_eventuallyEq eq, ?_⟩
  rw [jet, e r hr.1, ← mul_assoc]
  exact mul_pos hc (Real.rpow_pos_of_pos hr.1 _)

def riesz (s : ℝ) (x : Cloud) :=
  ∑ i, ∑ j, if j = i then 0 else 1 / dist (x i) (x j) ^ s

lemma riesz_eq (s : ℝ) (x : Cloud) :
    riesz s x = energy (fun r => r ^ (-(s/2))) x := by
  have h (r : ℝ) (hr : 0 ≤ r) : 1 / r ^ s = (r ^ (2:ℕ)) ^ (-(s/2)) := by
    rw [Real.rpow_neg (sq_nonneg r), ← Real.rpow_natCast, ← Real.rpow_mul hr]
    push_cast
    rw [show (2:ℝ)*(s/2) = s by ring, one_div]
  simp only [riesz, energy, h _ dist_nonneg]

/-- The regular 600-cell uniquely minimizes every inverse-power energy. -/
theorem riesz_minimum (s : ℝ) (hs : 0 < s) (x : Cloud) (hx : OnSphere x) :
    riesz s vertices ≤ riesz s x ∧
      (riesz s x = riesz s vertices ↔ Congruent vertices x) := by
  rw [riesz_eq, riesz_eq]
  have h := unique_minimum _ (power_strict (s/2) (by positivity)) x hx
  exact ⟨h.1, h.2, fun e => e.energy_eq vertices_onSphere hx _⟩

theorem newtonian_minimum (x : Cloud) (hx : OnSphere x) :
    10790 ≤ riesz 2 x ∧ (riesz 2 x = 10790 ↔ Congruent vertices x) := by
  have v : riesz 2 vertices = 10790 := by
    rw [riesz_eq, ← total_energy vertices_onSphere, total_vertices, shellSum]
    norm_num [Real.rpow_neg_one]
    have a : (2 - gold)⁻¹ = 1 + gold := by
      apply inv_eq_of_mul_eq_one_right
      linarith [golden]
    have b : (2 + gold)⁻¹ = (3 - gold)/5 := by
      apply inv_eq_of_mul_eq_one_right
      linarith [golden]
    have c : (3 - gold)⁻¹ = (2 + gold)/5 := by
      apply inv_eq_of_mul_eq_one_right
      linarith [golden]
    have d : (1 + gold)⁻¹ = 2 - gold := by
      apply inv_eq_of_mul_eq_one_right
      linarith [golden]
    ring_nf
    rw [a,b,c,d]
    ring
  simpa only [v] using riesz_minimum 2 (by norm_num) x hx

#print axioms cohn_kumar
#print axioms strict_finite_order
#print axioms riesz_minimum
#print axioms newtonian_minimum

end SixCell
