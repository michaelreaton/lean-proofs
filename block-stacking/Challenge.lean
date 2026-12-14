import Mathlib

/-!
# A single counterweight tower in Jung's shield architecture: statements

H. C. Jung, *Exact spinal overhangs for 32 through 60 blocks*, v1.0.1, doi:10.5281/zenodo.25078492,
§1, leaves open the exclusion of all single-tower stacks above 51 blocks.  This file states the
scalar model of that question: necessary conditions, derived in writing (not in Lean) from the
shield architecture of Jung's §§1–2, that a single tower satisfies at the loaded-spine optimum.

`Admissible N k t` says that `t 0 = 0`, `t k = N` and every increment `t r - t (r-1)` is at least
one; `score k t` is `F = ∑_{r=1}^k (1 - (t_{r-1} + 1/2) / t_r)`, the loaded-spine objective of
Jung, doi:10.5281/zenodo.24981304, §2; `Optimal N k t` says that `t` is admissible and scores at
least as well as every admissible sequence of every height.  `SingleTowerConditions` lists the
position bounds, the global moment inequality, the force and moment recursions and the retained
contact inequalities for a tower of `N - 2k` blocks on shield `j`, and `NoSingleTower N J` says
that at `N` blocks they have no solution for any optimal sequence and any shield `j` with `J j`.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace BlockTower

open Finset in
/-- An admissible load sequence of height `k` for `N` blocks: `t 0 = 0`, `t k = N`
and every increment `t r - t (r-1)` is at least one. -/
def Admissible (N k : ℕ) (t : ℕ → ℝ) : Prop :=
  1 ≤ k ∧ t 0 = 0 ∧ t k = N ∧ ∀ r, 1 ≤ r → r ≤ k → t (r - 1) + 1 ≤ t r

open Finset in
/-- The offset `d_r = 1 - (t_{r-1} + 1/2) / t_r`. -/
noncomputable def offset (t : ℕ → ℝ) (r : ℕ) : ℝ := 1 - (t (r - 1) + 1 / 2) / t r

open Finset in
/-- The score `F_k(t) = ∑_{r=1}^k (1 - (t_{r-1} + 1/2) / t_r)`. -/
noncomputable def score (k : ℕ) (t : ℕ → ℝ) : ℝ := ∑ r ∈ Icc 1 k, offset t r

open Finset in
/-- `t` (of height `k`) attains the loaded-spine optimum `S*(N)`: it is admissible
and scores at least as well as every admissible sequence of every height. -/
def Optimal (N k : ℕ) (t : ℕ → ℝ) : Prop :=
  Admissible N k t ∧ ∀ (k' : ℕ) (t' : ℕ → ℝ), Admissible N k' t' → score k' t' ≤ score k t

open Finset in
/-- The external load `ω_r = t_r - t_{r-1} - 1` on spine block `B_r`. -/
def extLoad (t : ℕ → ℝ) (r : ℕ) : ℝ := t r - t (r - 1) - 1

open Finset in
/-- The left edge `x_r = -1 + ∑_{s=r}^k d_s` of spine block `B_r`. -/
noncomputable def spineX (k : ℕ) (t : ℕ → ℝ) (r : ℕ) : ℝ :=
  -1 + ∑ s ∈ Icc r k, offset t s

open Finset in
/-- The tower loads: `V` blocks on shield `j`, none elsewhere. -/
noncomputable def towerLoad (V : ℝ) (j r : ℕ) : ℝ := if r = j then V else 0

open Finset in
/-- The necessary conditions for a single tower of `V = N - 2k` blocks on shield `j`,
with shield left edges `y`, bridge centre `c`, tower centre `p`, and the force `u i`
and moment `τ i` transmitted from shield `i-1` to shield `i`:

* contacts: `y i ≥ x (i+1) - 1` (shield `i` meets `B_{i+1}` at `x (i+1)`),
  `c ≥ x 1 - 1/2` (bridge meets `B_1` at `x 1`), `p ≥ y j` (tower over shield `j`);
* global moment: the centres of the `k` spine blocks, `k-1` shields, the bridge and
  the `V` tower blocks have total moment `≤ 0` (table reaction at or left of zero);
* forces `u i ≥ 0` for `1 ≤ i < k`, `u k = τ k = 0`, the force recursion for
  `1 ≤ i < k`, the moment recursion for `2 ≤ i < k`, and the two-sided contact
  inequalities `u i * y (i-1) ≤ τ i ≤ u i * (y i + 1)` for `2 ≤ i < k`.

Moments may have either sign. -/
def SingleTowerConditions (N k : ℕ) (t : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (c p : ℝ) (u τ : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < k → spineX k t (i + 1) - 1 ≤ y i) ∧
  spineX k t 1 - 1 / 2 ≤ c ∧
  y j ≤ p ∧
  (∑ i ∈ Icc 1 k, (spineX k t i + 1 / 2)) + (∑ i ∈ Icc 1 (k - 1), (y i + 1 / 2)) + c
      + ((N : ℝ) - 2 * k) * p ≤ 0 ∧
  (∀ i, 1 ≤ i → i < k → 0 ≤ u i) ∧
  u k = 0 ∧ τ k = 0 ∧
  (∀ i, 1 ≤ i → i < k →
      u i = u (i + 1) + extLoad t (i + 1) - 1 - towerLoad ((N : ℝ) - 2 * k) j i) ∧
  (∀ i, 2 ≤ i → i < k →
      τ i = τ (i + 1) + extLoad t (i + 1) * spineX k t (i + 1) - y i - 1 / 2
        - towerLoad ((N : ℝ) - 2 * k) j i * p) ∧
  (∀ i, 2 ≤ i → i < k → u i * y (i - 1) ≤ τ i ∧ τ i ≤ u i * (y i + 1))

open Finset in
/-- At `N` blocks, no optimal sequence admits a single tower (of `V = N - 2k > 0`
blocks) on any shield `j` with `1 ≤ j < k` satisfying `J j`. -/
def NoSingleTower (N : ℕ) (J : ℕ → Prop) : Prop :=
  ∀ (k : ℕ) (t : ℕ → ℝ), Optimal N k t → 2 * k < N →
    ∀ j, 1 ≤ j → j < k → J j →
      ¬ ∃ (y : ℕ → ℝ) (c p : ℝ) (u τ : ℕ → ℝ), SingleTowerConditions N k t j y c p u τ

open Finset in
/-- Main statement: no single tower on any shield for every `N ≥ 52`. -/
def MainStatement : Prop := ∀ N : ℕ, 52 ≤ N → NoSingleTower N (fun _ => True)

open Finset in
/-- No single tower on shield one for every `N ≥ 22`. -/
def ShieldOneStatement : Prop := ∀ N : ℕ, 22 ≤ N → NoSingleTower N (fun j => j = 1)

open Finset in
/-- No single tower on shield one or two for every `N ≥ 36`. -/
def ShieldTwoStatement : Prop := ∀ N : ℕ, 36 ≤ N → NoSingleTower N (fun j => j ≤ 2)

end BlockTower

namespace BlockTower.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **All shields.**  For every `N ≥ 52` no optimal sequence admits the scalar conditions of
a single tower on any shield. -/
theorem mainStatement : MainStatement := by
  sorry

/-- **The first two shields.**  For every `N ≥ 36` no optimal sequence admits the scalar
conditions of a single tower on shield one or two. -/
theorem shieldTwoStatement : ShieldTwoStatement := by
  sorry

/-- **The first shield.**  For every `N ≥ 22` no optimal sequence admits the scalar
conditions of a single tower on shield one. -/
theorem shieldOneStatement : ShieldOneStatement := by
  sorry

end BlockTower.Statement
