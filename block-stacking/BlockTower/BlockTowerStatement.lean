import Mathlib

/-!
# Single counterweight towers at the loaded-spine optimum: the scalar model

Frozen statement file.  Source: H. C. Jung, *Exact spinal overhangs for 32 through
60 blocks*, Zenodo 10.5281/zenodo.25078492 (v1.0.1, 11 December 2026), §1 last
paragraph ("the exclusion of all possible single-tower stacks above 51") and §2
(the equations on p. 2); the loaded-spine optimum as in Jung, Zenodo
10.5281/zenodo.24981304, §2 (`F_k`, increments `t_r - t_{r-1} ≥ 1`, `t_k = N`),
and the shield reconstruction of Zha–Zhuang–Chang, arXiv:2611.37113, Appendix A.1.

This file states a *scalar* model only: a list of necessary conditions that every
single-tower stack of the paper's shield architecture at the optimum satisfies (their
derivation from the architecture is written mathematics, in the accompanying paper).
Nothing here is about non-optimal stacks, other architectures, or Paterson–Zwick
Conjecture 3.9.

Indexing: spine blocks `B_1, …, B_k` from the top; `t r` is the cumulative load
transmitted downward by `B_r`, `t 0 = 0`, `t k = N`; shields `1, …, k-1`; the bridge
is shield `0`.  Values of `t` beyond `k` are irrelevant.
-/

namespace BlockTower

open Finset

/-- An admissible load sequence of height `k` for `N` blocks: `t 0 = 0`, `t k = N`
and every increment `t r - t (r-1)` is at least one. -/
def Admissible (N k : ℕ) (t : ℕ → ℝ) : Prop :=
  1 ≤ k ∧ t 0 = 0 ∧ t k = N ∧ ∀ r, 1 ≤ r → r ≤ k → t (r - 1) + 1 ≤ t r

/-- The offset `d_r = 1 - (t_{r-1} + 1/2) / t_r`. -/
noncomputable def offset (t : ℕ → ℝ) (r : ℕ) : ℝ := 1 - (t (r - 1) + 1 / 2) / t r

/-- The score `F_k(t) = ∑_{r=1}^k (1 - (t_{r-1} + 1/2) / t_r)`. -/
noncomputable def score (k : ℕ) (t : ℕ → ℝ) : ℝ := ∑ r ∈ Icc 1 k, offset t r

/-- `t` (of height `k`) attains the loaded-spine optimum `S*(N)`: it is admissible
and scores at least as well as every admissible sequence of every height. -/
def Optimal (N k : ℕ) (t : ℕ → ℝ) : Prop :=
  Admissible N k t ∧ ∀ (k' : ℕ) (t' : ℕ → ℝ), Admissible N k' t' → score k' t' ≤ score k t

/-- The external load `ω_r = t_r - t_{r-1} - 1` on spine block `B_r`. -/
def extLoad (t : ℕ → ℝ) (r : ℕ) : ℝ := t r - t (r - 1) - 1

/-- The left edge `x_r = -1 + ∑_{s=r}^k d_s` of spine block `B_r`. -/
noncomputable def spineX (k : ℕ) (t : ℕ → ℝ) (r : ℕ) : ℝ :=
  -1 + ∑ s ∈ Icc r k, offset t s

/-- The tower loads: `V` blocks on shield `j`, none elsewhere. -/
noncomputable def towerLoad (V : ℝ) (j r : ℕ) : ℝ := if r = j then V else 0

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

/-- At `N` blocks, no optimal sequence admits a single tower (of `V = N - 2k > 0`
blocks) on any shield `j` with `1 ≤ j < k` satisfying `J j`. -/
def NoSingleTower (N : ℕ) (J : ℕ → Prop) : Prop :=
  ∀ (k : ℕ) (t : ℕ → ℝ), Optimal N k t → 2 * k < N →
    ∀ j, 1 ≤ j → j < k → J j →
      ¬ ∃ (y : ℕ → ℝ) (c p : ℝ) (u τ : ℕ → ℝ), SingleTowerConditions N k t j y c p u τ

/-- Main statement: no single tower on any shield for every `N ≥ 52`. -/
def MainStatement : Prop := ∀ N : ℕ, 52 ≤ N → NoSingleTower N (fun _ => True)

/-- No single tower on shield one for every `N ≥ 22`. -/
def ShieldOneStatement : Prop := ∀ N : ℕ, 22 ≤ N → NoSingleTower N (fun j => j = 1)

/-- No single tower on shield one or two for every `N ≥ 36`. -/
def ShieldTwoStatement : Prop := ∀ N : ℕ, 36 ≤ N → NoSingleTower N (fun j => j ≤ 2)

end BlockTower
