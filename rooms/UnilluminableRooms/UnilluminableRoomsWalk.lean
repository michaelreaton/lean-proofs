import UnilluminableRooms.UnilluminableRoomsSearch

/-!
# Unilluminable rooms: closed walks

Walk-level facts used by the soundness proof of the search: turn counts, the "no two
consecutive straight vertices" counting lemma, Chebyshev distance along a walk, and the codes of
points.
-/

namespace UnilluminableRooms

/-- The walk `w` turns at vertex `n` (`n ≥ 1`). -/
def TurnAt (w : ℕ → Pt) (n : ℕ) : Prop := w (n + 1) - w n ≠ w n - w (n - 1)

instance (w : ℕ → Pt) (n : ℕ) : Decidable (TurnAt w n) := by unfold TurnAt; infer_instance

/-- Number of turns at vertices `a, a+1, …, a+L-1`. -/
def tsum (w : ℕ → Pt) (a L : ℕ) : ℕ :=
  ∑ k ∈ Finset.range L, if TurnAt w (a + k) then 1 else 0

/-- A normalised closed walk with at most nine turns: the boundary of a room after rotating the
cycle to its lexicographically least vertex and translating that vertex into `{0,1}²`. -/
structure Good (w : ℕ → Pt) (b : ℕ) : Prop where
  b3 : 3 ≤ b
  per : ∀ k, w (k + b) = w k
  inj : ∀ i j, i < b → j < b → w i = w j → i = j
  start : 0 ≤ (w 0).1 ∧ (w 0).1 ≤ 1 ∧ 0 ≤ (w 0).2 ∧ (w 0).2 ≤ 1
  lexmin : ∀ k, k < b → (w 0).1 < (w k).1 ∨ ((w 0).1 = (w k).1 ∧ (w 0).2 ≤ (w k).2)
  step : ∀ k, IsStep (w k) (w (k + 1))
  corner : ∀ k, 1 ≤ k → ¬ IsAPoint (w k) → TurnAt w k
  turns : tsum w 1 b ≤ 9

theorem tsum_succ' (w : ℕ → Pt) (a L : ℕ) :
    tsum w a (L + 1) = (if TurnAt w a then 1 else 0) + tsum w (a + 1) L := by
  unfold tsum
  rw [Finset.sum_range_succ', add_comm, add_zero]
  congr 1
  apply Finset.sum_congr rfl; intro k _; rw [show a + (k + 1) = a + 1 + k by ring]

theorem tsum_add (w : ℕ → Pt) (a L M : ℕ) : tsum w a (L + M) = tsum w a L + tsum w (a + L) M := by
  unfold tsum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl; intro k _; rw [add_assoc]

theorem tsum_mono (w : ℕ → Pt) (a L M : ℕ) (h : L ≤ M) : tsum w a L ≤ tsum w a M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tsum_add]; omega

/-- If no two consecutive vertices go straight, at least half of the vertices turn. -/
theorem half_le_tsum (w : ℕ → Pt) :
    ∀ L a, (∀ k, k + 1 < L → ¬ TurnAt w (a + k) → TurnAt w (a + k + 1)) → L / 2 ≤ tsum w a L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro a h
    match L, ih, h with
    | 0, _, _ => simp
    | 1, _, _ => simp
    | L + 2, ih, h =>
      by_cases ha : TurnAt w a
      · have := ih (L + 1) (by omega) (a + 1) (fun k hk hn => by
          have := h (k + 1) (by omega) (by rwa [show a + (k + 1) = a + 1 + k by ring])
          rwa [show a + (k + 1) + 1 = a + 1 + k + 1 by ring] at this)
        rw [tsum_succ', if_pos ha]; omega
      · have h1 : TurnAt w (a + 1) := by simpa using h 0 (by omega) (by simpa using ha)
        have := ih L (by omega) (a + 2) (fun k hk hn => by
          have := h (k + 2) (by omega) (by rwa [show a + (k + 2) = a + 2 + k by ring])
          rwa [show a + (k + 2) + 1 = a + 2 + k + 1 by ring] at this)
        rw [tsum_succ', tsum_succ', if_neg ha, if_pos h1]
        rw [show a + 1 + 1 = a + 2 by ring]; omega

/-- Chebyshev distance of lattice points. -/
def chebZ (p q : Pt) : ℕ := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs

theorem chebZ_step {p q r : Pt} (h : IsStep p q) : chebZ p r ≤ chebZ q r + 1 := by
  unfold chebZ; unfold IsStep at h; omega

section Good

variable {w : ℕ → Pt} {b : ℕ} (hg : Good w b)
include hg

theorem Good.straight_A {k : ℕ} (hk : 1 ≤ k) (h : ¬ TurnAt w k) : IsAPoint (w k) := by
  by_contra hA; exact h (hg.corner k hk hA)

/-- A straight vertex is followed by a turn. -/
theorem Good.turn_after {k : ℕ} (hk : 1 ≤ k) (h : ¬ TurnAt w k) : TurnAt w (k + 1) :=
  hg.corner (k + 1) (by omega) (not_both_A (hg.step k) (hg.straight_A hk h))

theorem Good.half (a L : ℕ) (ha : 1 ≤ a) : L / 2 ≤ tsum w a L :=
  half_le_tsum w L a (fun k _ hn => hg.turn_after (by omega) hn)

theorem Good.b_le : b ≤ 19 := by
  have := hg.half 1 b le_rfl
  have := hg.turns
  omega

theorem Good.per' (k : ℕ) : w k = w (k % b) := by
  conv_lhs => rw [← Nat.mod_add_div k b]
  induction k / b with
  | zero => simp
  | succ q ih => rw [show k % b + b * (q + 1) = k % b + b * q + b by ring, hg.per, ih]

theorem Good.cheb_back {k : ℕ} (hk : k ≤ b) : chebZ (w k) (w b) ≤ b - k := by
  induction h : b - k generalizing k with
  | zero => have : k = b := by omega
            subst this; simp [chebZ]
  | succ d ih =>
    have := ih (k := k + 1) (by omega) (by omega)
    have := chebZ_step (r := w b) (hg.step k)
    omega

theorem Good.cheb_fwd (k : ℕ) : chebZ (w k) (w 0) ≤ k := by
  induction k with
  | zero => simp [chebZ]
  | succ k ih =>
    have := chebZ_step (r := w 0) (isStep_symm (hg.step k))
    omega

/-- Every vertex is within Chebyshev distance `9` of the start. -/
theorem Good.near (k : ℕ) : chebZ (w k) (w 0) ≤ 9 := by
  rw [hg.per' k]
  have hk : k % b < b := Nat.mod_lt _ (by have := hg.b3; omega)
  have h1 := hg.cheb_fwd (k % b)
  have h2 := hg.cheb_back hk.le
  have hb := hg.b_le
  have : w b = w 0 := by simpa using hg.per 0
  rw [this] at h2
  omega

theorem Good.coords (k : ℕ) : -9 ≤ (w k).1 ∧ (w k).1 ≤ 10 ∧ -9 ≤ (w k).2 ∧ (w k).2 ≤ 10 := by
  have := hg.near k
  have := hg.start
  unfold chebZ at *
  omega

/-- The Chebyshev prune is sound. -/
theorem Good.cheb_prune {m : ℕ} (hm : m + 1 < b) :
    tsum w 1 m + chebZ (w (m + 1)) (w 0) / 2 ≤ 9 := by
  have hsplit : tsum w 1 b = tsum w 1 m + tsum w (1 + m) (b - m) := by
    rw [← tsum_add]; congr 1; omega
  have h1 := hg.half (m + 1) (b - m - 1) (by omega)
  have h2 := tsum_mono w (1 + m) (b - m - 1) (b - m) (by omega)
  have h3 := hg.cheb_back (k := m + 1) hm.le
  have : w b = w 0 := by simpa using hg.per 0
  rw [this] at h3
  have := hg.turns
  rw [show 1 + m = m + 1 by ring] at hsplit h2
  omega

end Good

end UnilluminableRooms
