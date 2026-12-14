import LatinImbalance.LatinImbalanceFullMain

/-! # Stacking relaxed templates -/

namespace LatinImbalanceFull
open LatinImbalance Finset Filter
open scoped BigOperators Topology

private lemma stack {a b n : ℕ} (p : Fin a → Equiv.Perm (Fin n))
    (q : Fin b → Equiv.Perm (Fin n)) :
    energy (Fin.append p q) ≤ energy p + energy q := by
  have pair (x y : Fin n) :
      deviation (points (Fin.append p q) x) (points (Fin.append p q) y) ≤
        deviation (points p x) (points p y) + deviation (points q x) (points q y) := by
    unfold deviation
    rw [Fin.sum_univ_add, Nat.cast_add, add_div, add_sub_add_comm]
    simp only [points, Fin.append_left, Fin.append_right]
    exact abs_add_le _ _
  have h := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun y _ => pair x y
  simp only [expect_add_distrib] at h
  unfold energy
  linarith

private lemma optimum {a n : ℕ} (h : a ≤ n) :
    ∃ L : LatinRect a n, (L.imbalance : ℝ) = B a n := by
  let := nonempty_latinRect h
  let f := fun L : LatinRect a n => (L.imbalance : ℝ)
  obtain ⟨_, hm⟩ := (Set.finite_range f).isCompact.exists_isLeast (Set.range_nonempty f)
  obtain ⟨L, hL⟩ := hm.1
  exact ⟨L, hL.trans hm.csInf_eq.symm⟩

/-- Cross-block collisions do not affect the limiting coefficient. -/
theorem subadditive (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    coefficient (a + b) ≤ coefficient a + coefficient b := by
  have h := ((convergence ha).add (convergence hb)).add
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop ((a : ℝ) + b))
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (a + b)] with n hn
  let : NeZero n := ⟨by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨L, hL⟩ := optimum (show a ≤ n by omega)
  obtain ⟨R, hR⟩ := optimum (show b ≤ n by omega)
  have hl := (energy_bounds L).2
  have hr := (energy_bounds R).2
  rw [hL] at hl
  rw [hR] at hr
  refine (template_bound (by omega : 1 ≤ n) (Fin.append L.col R.col)).trans ?_
  refine (add_le_add (stack L.col R.col) le_rfl).trans ?_
  push_cast
  field_simp at hl hr ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sq_nonneg (n : ℝ)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg (n : ℝ))]

end LatinImbalanceFull
