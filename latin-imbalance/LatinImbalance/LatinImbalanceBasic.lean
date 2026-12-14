import LatinImbalance.LatinImbalanceStatement

/-!
# Latin rectangles: basic facts about the imbalance

* `two_mul_imbalance`: `2 I = ∑_{u ≠ v} |d(u, v) − t|` (ordered pairs);
* `PosRect`: a rectangle on an arbitrary finite symbol type with natural-number positions, and
  `PosRect.exists_latinRect`, which relabels it as a `LatinRect k n` with the same imbalance;
* `cyclic`: the cyclic rectangle, so `LatinRect k n` is nonempty for `k ≤ n`;
* `B_le`, `le_B`: the minimum `B k n`.
-/

namespace LatinImbalance

open Finset

variable {k n : ℕ}

namespace LatinRect

lemma dist_comm (L : LatinRect k n) (u v : Fin n) : L.dist u v = L.dist v u := by
  unfold dist
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

lemma dist_self (L : LatinRect k n) (u : Fin n) : L.dist u u = 0 := by
  simp [dist]

/-- The imbalance as half the sum over ordered pairs of distinct symbols. -/
lemma two_mul_imbalance (L : LatinRect k n) :
    2 * L.imbalance = ∑ u : Fin n, ∑ v : Fin n,
      if u ≠ v then |L.dist u v - target k n| else 0 := by
  have h : ∀ u v : Fin n, (if u ≠ v then |L.dist u v - target k n| else 0) =
      (if u < v then |L.dist u v - target k n| else 0) +
        (if v < u then |L.dist v u - target k n| else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, L.dist_comm v u]
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u then |L.dist v u - target k n| else 0)]
  unfold imbalance
  ring

end LatinRect

/-- A rectangle on a finite symbol type `α`: `pos i x` is the column of symbol `x` in row `i`. -/
structure PosRect (k n : ℕ) (α : Type*) [Fintype α] where
  pos : Fin k → α → ℕ
  lt : ∀ i x, pos i x < n
  inj : ∀ i, Function.Injective (pos i)
  col_inj : ∀ x, Function.Injective fun i => pos i x

namespace PosRect

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The distance of two symbols. -/
def dist (P : PosRect k n α) (x y : α) : ℚ :=
  ∑ i : Fin k, |((P.pos i x : ℕ) : ℚ) - ((P.pos i y : ℕ) : ℚ)|

/-- Relabel the symbols of a `PosRect` by `Fin n`. -/
theorem exists_latinRect (P : PosRect k n α) (hcard : Fintype.card α = n) :
    ∃ L : LatinRect k n, 2 * L.imbalance = ∑ x : α, ∑ y : α,
      if x ≠ y then |P.dist x y - target k n| else 0 := by
  classical
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let f : Fin k → α → Fin n := fun i x => ⟨P.pos i x, P.lt i x⟩
  have finj : ∀ i, Function.Injective (f i) := by
    intro i x y h
    exact P.inj i (by simpa [f] using congrArg Fin.val h)
  have fbij : ∀ i, Function.Bijective (f i) := fun i =>
    (Fintype.bijective_iff_injective_and_card (f i)).mpr ⟨finj i, by simp [hcard]⟩
  let row : Fin k → α ≃ Fin n := fun i => Equiv.ofBijective (f i) (fbij i)
  have hcol : ∀ i (u : Fin n), ((e.symm.trans (row i)) u : ℕ) = P.pos i (e.symm u) := by
    intro i u; rfl
  refine ⟨⟨fun i => e.symm.trans (row i), ?_⟩, ?_⟩
  · intro u i j h
    exact P.col_inj (e.symm u) (congrArg Fin.val h)
  · rw [LatinRect.two_mul_imbalance]
    have hd : ∀ u v : Fin n, LatinRect.dist ⟨fun i => e.symm.trans (row i), fun u i j h =>
        P.col_inj (e.symm u) (congrArg Fin.val h)⟩ u v =
        P.dist (e.symm u) (e.symm v) := by
      intro u v
      unfold LatinRect.dist dist
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcol, hcol]
    simp_rw [hd]
    rw [← e.symm.sum_comp (fun x => ∑ y : α, if x ≠ y then |P.dist x y - target k n| else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← e.symm.sum_comp (fun y => if e.symm u ≠ y then |P.dist (e.symm u) y - target k n| else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [e.symm.injective.ne_iff]

end PosRect

/-- The cyclic rectangle `cᵢ(u) = u + i mod n`. -/
def cyclicPos (k n : ℕ) (hk : k ≤ n) : PosRect k n (Fin n) where
  pos i x := (x + i) % n
  lt i x := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  inj i x y h := by
    have h' : x.val % n = y.val % n := Nat.ModEq.add_right_cancel' (i : ℕ) h
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h'
    exact Fin.ext h'
  col_inj x i j h := by
    have h' : (i : ℕ) % n = (j : ℕ) % n := Nat.ModEq.add_left_cancel' (x : ℕ) h
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hk), Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hk)] at h'
    exact Fin.ext h'

lemma nonempty_latinRect (hk : k ≤ n) : Nonempty (LatinRect k n) := by
  obtain ⟨L, -⟩ := (cyclicPos k n hk).exists_latinRect (by simp)
  exact ⟨L⟩

lemma B_le (L : LatinRect k n) : B k n ≤ ((L.imbalance : ℚ) : ℝ) :=
  ciInf_le (Set.finite_range _).bddBelow L

lemma le_B (hk : k ≤ n) {c : ℝ} (h : ∀ L : LatinRect k n, c ≤ ((L.imbalance : ℚ) : ℝ)) :
    c ≤ B k n := by
  have := nonempty_latinRect hk
  exact le_ciInf h

end LatinImbalance
