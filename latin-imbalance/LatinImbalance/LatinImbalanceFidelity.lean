import LatinImbalance.LatinImbalanceMain

/-!
# Latin rectangles: fidelity checks for the statement

* `ofRows`, `ofRows_entry`, `eq_ofRows`: `LatinRect k n` is exactly the textbook notion of §2 of
  arXiv:2611.06003: arrays whose rows are permutations of the symbols and whose columns have no
  repeated symbol, with `col i u` the column of symbol `u` in row `i`.
* `imb3F`, `imb3_eq`: an integer form `3 I` of the imbalance that the kernel can evaluate.
* `fig1_imbalance`, `r49_imbalance`, `r711_imbalance`: the paper's Figure 1 rectangle (3 × 9,
  `I = 56`) and its printed 4 × 9 (`53.3`) and 7 × 11 (`84.0`) rectangles, entered as printed
  (symbols shifted down by one), evaluate to the values the paper reports.
* `B_two_three`: `B 2 3 = 4/3` by exhaustion, agreeing with an independent brute force.
-/

namespace LatinImbalance

open Finset

variable {k n : ℕ}

/-! ### Arrays -/

/-- The rectangle with rows `rows i : column ↦ symbol`. -/
noncomputable def ofRows (rows : Fin k → Fin n → Fin n) (hrow : ∀ i, Function.Bijective (rows i))
    (hcol : ∀ j, Function.Injective fun i => rows i j) : LatinRect k n where
  col i := (Equiv.ofBijective (rows i) (hrow i)).symm
  col_inj u i i' h := by
    apply hcol ((Equiv.ofBijective (rows i) (hrow i)).symm u)
    simp only
    have e1 := (Equiv.ofBijective (rows i) (hrow i)).apply_symm_apply u
    have e2 := (Equiv.ofBijective (rows i') (hrow i')).apply_symm_apply u
    simp only [Equiv.ofBijective_apply] at e1 e2
    have h' : (Equiv.ofBijective (rows i) (hrow i)).symm u =
        (Equiv.ofBijective (rows i') (hrow i')).symm u := h
    rw [e1, h', e2]

/-- In `ofRows`, `col i u` is the column of symbol `u` in row `i`. -/
lemma ofRows_entry (rows : Fin k → Fin n → Fin n) (hrow) (hcol) (i : Fin k) (u : Fin n) :
    rows i ((ofRows rows hrow hcol).col i u) = u :=
  (Equiv.ofBijective (rows i) (hrow i)).apply_symm_apply u

/-- Every rectangle comes from its array `A i j = (col i)⁻¹ j`, whose rows are permutations and
whose columns have no repeated symbol. -/
lemma eq_ofRows (L : LatinRect k n) :
    ∃ hrow hcol, L = ofRows (fun i => (L.col i).symm) hrow hcol := by
  have hrow : ∀ i, Function.Bijective (L.col i).symm := fun i => (L.col i).symm.bijective
  have hcol : ∀ j, Function.Injective fun i => (L.col i).symm j := by
    intro j i i' h
    simp only at h
    apply L.col_inj ((L.col i).symm j)
    simp only
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
  refine ⟨hrow, hcol, ?_⟩
  cases L with
  | mk col col_inj =>
    simp only [ofRows]
    congr 1
    funext i
    apply Equiv.ext
    intro u
    apply (Equiv.ofBijective _ (hrow i)).injective
    rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    exact Equiv.symm_apply_apply (col i) u

/-! ### An integer form of the imbalance -/

/-- `3 I = ∑_{u<v} |3 d(u, v) − k (n + 1)|` from the column functions. -/
def imb3F (k n : ℕ) (c : Fin k → Fin n → Fin n) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then
    |3 * (∑ i : Fin k, |((c i u : ℕ) : ℤ) - ((c i v : ℕ) : ℤ)|) - (k : ℤ) * ((n : ℤ) + 1)| else 0

lemma abs_three_mul_sub (X Y : ℚ) : |3 * X - Y| = 3 * |X - Y / 3| := by
  rw [show 3 * X - Y = 3 * (X - Y / 3) by ring, abs_mul]; norm_num

lemma imb3_eq (L : LatinRect k n) : ((imb3F k n fun i u => L.col i u : ℤ) : ℚ) = 3 * L.imbalance := by
  unfold imb3F LatinRect.imbalance LatinRect.dist target
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact abs_three_mul_sub _ _
  · simp

/-- A rectangle from explicit column and row tables. -/
def ofTables (cols rows : Fin k → Fin n → Fin n) (h1 : ∀ i u, rows i (cols i u) = u)
    (h2 : ∀ i j, cols i (rows i j) = j) (hc : ∀ u, Function.Injective fun i => cols i u) :
    LatinRect k n where
  col i := ⟨cols i, rows i, h1 i, h2 i⟩
  col_inj := hc

/-! ### The paper's printed rectangles -/

def fig1Rows : Fin 3 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8], ![7, 2, 0, 5, 6, 3, 4, 8, 1], ![3, 4, 7, 0, 8, 2, 1, 5, 6]]
def fig1Cols : Fin 3 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8], ![2, 8, 1, 5, 6, 3, 4, 0, 7], ![3, 6, 5, 0, 1, 7, 8, 2, 4]]

/-- Figure 1 of the paper (rows `1 2 … 9 / 8 3 1 6 7 4 5 9 2 / 4 5 8 1 9 3 2 6 7`). -/
def fig1 : LatinRect 3 9 := ofTables fig1Cols fig1Rows (by decide) (by decide) (by decide)

theorem fig1_imbalance : fig1.imbalance = 56 := by
  have h : imb3F 3 9 (fun i u => fig1.col i u) = 168 := by decide +kernel
  have := imb3_eq fig1
  rw [h] at this
  push_cast at this
  linarith

def r49Rows : Fin 4 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8], ![4, 0, 6, 2, 8, 1, 5, 3, 7], ![1, 6, 7, 4, 3, 2, 8, 0, 5],
    ![2, 7, 4, 5, 1, 8, 0, 6, 3]]
def r49Cols : Fin 4 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8], ![1, 5, 3, 7, 0, 6, 2, 8, 4], ![7, 0, 5, 4, 3, 8, 1, 2, 6],
    ![6, 4, 0, 8, 2, 3, 7, 1, 5]]

/-- The paper's 4 × 9 rectangle of value 53.3. -/
def r49 : LatinRect 4 9 := ofTables r49Cols r49Rows (by decide) (by decide) (by decide)

theorem r49_imbalance : r49.imbalance = 160 / 3 := by
  have h : imb3F 4 9 (fun i u => r49.col i u) = 160 := by decide +kernel
  have := imb3_eq r49
  rw [h] at this
  push_cast at this
  linarith

def r711Rows : Fin 7 → Fin 11 → Fin 11 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], ![2, 4, 9, 10, 0, 3, 5, 6, 1, 8, 7],
    ![5, 10, 3, 2, 8, 7, 0, 4, 9, 1, 6], ![8, 0, 6, 5, 9, 2, 4, 3, 7, 10, 1],
    ![4, 5, 8, 1, 10, 6, 2, 9, 0, 7, 3], ![7, 2, 5, 9, 1, 0, 10, 8, 6, 3, 4],
    ![9, 3, 1, 8, 5, 4, 7, 0, 10, 6, 2]]
def r711Cols : Fin 7 → Fin 11 → Fin 11 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], ![4, 8, 0, 5, 1, 6, 7, 10, 9, 2, 3],
    ![6, 9, 3, 2, 7, 0, 10, 5, 4, 8, 1], ![1, 10, 5, 7, 6, 3, 2, 8, 0, 4, 9],
    ![8, 3, 6, 10, 0, 1, 5, 9, 2, 7, 4], ![5, 4, 1, 9, 10, 2, 8, 0, 7, 3, 6],
    ![7, 2, 10, 1, 5, 4, 9, 6, 3, 0, 8]]

/-- The paper's 7 × 11 rectangle of value 84.0. -/
def r711 : LatinRect 7 11 := ofTables r711Cols r711Rows (by decide) (by decide) (by decide)

theorem r711_imbalance : r711.imbalance = 84 := by
  have h : imb3F 7 11 (fun i u => r711.col i u) = 252 := by decide +kernel
  have := imb3_eq r711
  rw [h] at this
  push_cast at this
  linarith

/-! ### A brute-force value of `B` -/

lemma imb3F_two_three : ∀ c : Fin 2 → Fin 3 → Fin 3, (∀ i, Function.Injective (c i)) →
    (∀ u, c 0 u ≠ c 1 u) → 4 ≤ imb3F 2 3 c := by decide +kernel

def cyc23 : LatinRect 2 3 :=
  ofTables ![![0, 1, 2], ![1, 2, 0]] ![![0, 1, 2], ![2, 0, 1]] (by decide) (by decide) (by decide)

theorem B_two_three : B 2 3 = 4 / 3 := by
  apply le_antisymm
  · have h : imb3F 2 3 (fun i u => cyc23.col i u) = 4 := by decide +kernel
    have e := imb3_eq cyc23
    rw [h] at e
    have hI : cyc23.imbalance = 4 / 3 := by push_cast at e; linarith
    have hB := B_le cyc23
    rw [hI] at hB
    norm_num at hB
    exact hB
  · refine le_B (by norm_num) fun L => ?_
    have h := imb3F_two_three (fun i u => L.col i u) (fun i => (L.col i).injective)
      (fun u h => by
        have := L.col_inj u h
        exact absurd this (by decide))
    have e := imb3_eq L
    have : (4 : ℚ) / 3 ≤ L.imbalance := by
      have : (4 : ℚ) ≤ (imb3F 2 3 fun i u => L.col i u : ℤ) := by exact_mod_cast h
      linarith
    have h' : (((4 : ℚ) / 3 : ℚ) : ℝ) ≤ ((L.imbalance : ℚ) : ℝ) := by exact_mod_cast this
    norm_num at h'
    exact h'

end LatinImbalance
