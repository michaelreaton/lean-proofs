import BosonBunching.BosonBunchingGlynn
import BosonBunching.BosonBunchingGaussian

/-!
# Bridge for the 19-photon witness: `ℤ[i] → ℂ`, breadth-first merging, assembly

* `toCI_glyG`, `glyG_rowsOf19`: the Gaussian-integer Glynn recursion computes
  `2^19 · perm` of the evaluated `19 × 19` matrix (via `glyR_zero_eq_permanent`).
* `wsum_mergeIn`, `wsum_branch`, `wsum_preLin`: merging equal column-sum vectors in the
  breadth-first prefix preserves the weighted sum of subtree values.
* `glyG_assemble`: prefix plus table-checked subtrees gives the full recursion.
-/

namespace BosonBunching

open Matrix

/-- `(a, b) ↦ a + b i`. -/
noncomputable def toCI (z : G) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

lemma toCI_gAdd (x y : G) : toCI (gAdd x y) = toCI x + toCI y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [gAdd, toCI]; push_cast; ring

lemma toCI_gSub (x y : G) : toCI (gSub x y) = toCI x - toCI y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [gSub, toCI]; push_cast; ring

lemma toCI_gMul (x y : G) : toCI (gMul x y) = toCI x * toCI y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [gMul, toCI]; push_cast
  linear_combination (-(b : ℂ) * d) * Complex.I_sq

lemma toCI_gConj (x : G) : toCI (gConj x) = star (toCI x) := by
  obtain ⟨a, b⟩ := x
  simp only [gConj, toCI]; push_cast
  simp

lemma toCI_gSmul (w : ℤ) (x : G) : toCI (gSmul w x) = (w : ℂ) * toCI x := by
  obtain ⟨a, b⟩ := x
  simp only [gSmul, toCI]; push_cast; ring

lemma toCI_int (a : ℤ) : toCI (a, 0) = (a : ℂ) := by simp [toCI]

lemma toCI_gProd (c : List G) : toCI (gProd c) = (c.map toCI).prod := by
  induction c with
  | nil => simp [gProd, toCI]
  | cons x xs ih => simp [gProd, toCI_gMul, ih]

lemma map_zipWith_homI (f : G → G → G) (g : ℂ → ℂ → ℂ)
    (h : ∀ x y, toCI (f x y) = g (toCI x) (toCI y)) (c r : List G) :
    (List.zipWith f c r).map toCI = List.zipWith g (c.map toCI) (r.map toCI) := by
  rw [List.map_zipWith, List.zipWith_map]
  simp [h]

theorem toCI_glyG : ∀ (rows : List (List G)) (c : List G),
    toCI (glyG rows c) = glyR (rows.map (List.map toCI)) (c.map toCI)
  | [], c => by simp [glyG, glyR, toCI_gProd]
  | r :: rs, c => by
    simp only [glyG, glyR, List.map_cons, toCI_gSub, toCI_glyG rs]
    rw [map_zipWith_homI gAdd (· + ·) toCI_gAdd, map_zipWith_homI gSub (· - ·) toCI_gSub]

theorem glyG_rowsOf19 (f : Nat → Nat → G) :
    toCI (glyG (rowsOf19 f) zero19) =
      2 ^ 19 * (Matrix.of fun (i j : Fin 19) => toCI (f i j)).permanent := by
  have h1 : (rowsOf19 f).map (List.map toCI) =
      List.ofFn fun i => List.ofFn fun j => (Matrix.of fun (i j : Fin 19) => toCI (f i j)) i j := by
    simp [rowsOf19]
  have h2 : zero19.map toCI = List.ofFn fun (_ : Fin 19) => (0 : ℂ) := by
    rw [zero19, List.map_replicate, List.ofFn_const]
    simp [toCI]
  rw [toCI_glyG, h1, h2, glyR_zero_eq_permanent]

/-! ### Weighted lists of column-sum vectors -/

/-- `∑ w · F c` over a weighted list, in `ℂ`. -/
noncomputable def wsum (F : List G → ℂ) (L : List (ℤ × List G)) : ℂ :=
  (L.map fun p => (p.1 : ℂ) * F p.2).sum

@[simp] lemma wsum_nil (F : List G → ℂ) : wsum F [] = 0 := by simp [wsum]
@[simp] lemma wsum_cons (F : List G → ℂ) (p : ℤ × List G) (L : List (ℤ × List G)) :
    wsum F (p :: L) = (p.1 : ℂ) * F p.2 + wsum F L := by simp [wsum]

lemma wsum_mergeIn (F : List G → ℂ) (w : ℤ) (c : List G) :
    ∀ L, wsum F (mergeIn w c L) = (w : ℂ) * F c + wsum F L
  | [] => by simp [mergeIn]
  | (w', c') :: L => by
    unfold mergeIn
    split_ifs with h
    · subst h; simp; ring
    · simp [wsum_mergeIn F w c L]; ring

lemma wsum_branch (F : List G → ℂ) (r : List G) :
    ∀ L, wsum F (branch r L) =
      wsum (fun c => F (List.zipWith gAdd c r) - F (List.zipWith gSub c r)) L
  | [] => by simp [branch]
  | p :: L => by
    have : branch r (p :: L) =
        mergeIn p.1 (List.zipWith gAdd p.2 r) (mergeIn (-p.1) (List.zipWith gSub p.2 r)
          (branch r L)) := rfl
    rw [this, wsum_mergeIn, wsum_mergeIn, wsum_branch F r L, wsum_cons]
    push_cast; ring

lemma wsum_preLin (rest : List (List G)) :
    ∀ (pre : List (List G)) (L : List (ℤ × List G)),
      wsum (fun c => toCI (glyG rest c)) (preLin pre L) =
        wsum (fun c => toCI (glyG (pre ++ rest) c)) L
  | [], L => by simp [preLin]
  | r :: pre, L => by
    have : preLin (r :: pre) L = preLin pre (branch r L) := rfl
    rw [this, wsum_preLin rest pre, wsum_branch]
    simp only [List.cons_append, glyG, toCI_gSub]

lemma wsum_congr (F F' : List G → ℂ) (L : List (ℤ × List G)) (h : ∀ p ∈ L, F p.2 = F' p.2) :
    wsum F L = wsum F' L := by
  unfold wsum
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

lemma toCI_linSumG (f : List G → G) :
    ∀ L, toCI (linSumG f L) = wsum (fun c => toCI (f c)) L
  | [] => by simp [linSumG, toCI]
  | p :: L => by
    have : linSumG f (p :: L) = gAdd (gSmul p.1 (f p.2)) (linSumG f L) := rfl
    rw [this, toCI_gAdd, toCI_gSmul, toCI_linSumG f L, wsum_cons]

theorem tableLeafG_eq (T : List (List G × G)) (rest : List (List G))
    (hT : ∀ p ∈ T, glyG rest p.1 = p.2) (c : List G) (hc : c ∈ T.map Prod.fst) :
    tableLeafG T c = glyG rest c := by
  unfold tableLeafG
  cases hf : T.find? (fun p => decide (p.1 = c)) with
  | none =>
    exfalso
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    rw [List.find?_eq_none] at hf
    exact absurd (hf p hp) (by simp)
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hpc := List.find?_some hf
    simp only [decide_eq_true_eq] at hpc
    simp only
    rw [← hT p hp, hpc]

/-- Assembly: the merged breadth-first prefix plus table-checked subtrees computes `glyG`. -/
theorem glyG_assemble (rows : List (List G)) (k : ℕ) (rest : List (List G))
    (hrest : rows.drop k = rest) (T : List (List G × G)) (hT : ∀ p ∈ T, glyG rest p.1 = p.2)
    (v : G) (hv : linSumG (tableLeafG T) (preLin (rows.take k) [(1, zero19)]) = v)
    (hcov : ∀ p ∈ preLin (rows.take k) [(1, zero19)], p.2 ∈ T.map Prod.fst) :
    toCI (glyG rows zero19) = toCI v := by
  have h1 := wsum_preLin rest (rows.take k) [(1, zero19)]
  rw [← hrest, List.take_append_drop] at h1
  simp only [wsum_cons, wsum_nil, Int.cast_one, one_mul, add_zero] at h1
  rw [← h1, ← hv, toCI_linSumG]
  refine wsum_congr _ _ _ fun p hp => ?_
  rw [tableLeafG_eq T rest hT p.2 (hcov p hp), hrest]

end BosonBunching
