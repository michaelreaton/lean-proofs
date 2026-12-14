import Mathlib
import BosonBunching.BosonBunchingEisenstein

/-!
# Glynn's formula, the Glynn list recursion, and evaluation `ℤ[ω] → ℂ`

* `glynn_division_free`: `2^n · perm A = ∑_{δ ∈ {±1}^n} (∏ δ_k) ∏_j ∑_i δ_i A_{ij}` over any
  commutative ring. Ported from an earlier, unpublished formalisation (statement and proof
  re-checked here, three helper lemmas included); Glynn (2010), not new.
* `glyR_ofFn`, `glyR_zero_eq_permanent`: the list recursion `glyR` (rows added to or
  subtracted from a running column-sum vector) equals that sign sum.
* `toC_gly`, `gly_rowsOf`: the kernel-computable recursion `gly` over Eisenstein pairs maps
  to `glyR` over `ℂ` under `(u, v) ↦ u + v ω`, `ω = -1/2 + (√3/2) i`.
* `glyWith_eq`, `tableLeaf_eq`: splitting the recursion into independently checked subtrees.
-/

namespace BosonBunching

open scoped BigOperators
open Finset Matrix

section Generic
variable {R : Type*} [CommRing R]

/-- Sign of a Boolean pattern entry: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : R := if b then 1 else -1

@[simp] lemma sgn_true : (sgn true : R) = 1 := rfl
@[simp] lemma sgn_false : (sgn false : R) = -1 := rfl

/-- Glynn recursion over an arbitrary commutative ring. -/
def glyR : List (List R) → List R → R
  | [], c => c.prod
  | r :: rs, c => glyR rs (List.zipWith (· + ·) c r) - glyR rs (List.zipWith (· - ·) c r)

omit [CommRing R] in
lemma zipWith_ofFn {α : Type*} {n : ℕ} (f : α → α → α) (a b : Fin n → α) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun j => f (a j) (b j) := by
  apply List.ext_get
  · simp
  · intro i h1 h2; simp

theorem glyR_ofFn {n : ℕ} : ∀ {k : ℕ} (M : Fin k → Fin n → R) (c : Fin n → R),
    glyR (List.ofFn fun i => List.ofFn (M i)) (List.ofFn c) =
      ∑ δ : Fin k → Bool, (∏ i, (sgn (δ i) : R)) * ∏ j, (c j + ∑ i, sgn (δ i) * M i j)
  | 0, M, c => by
    simp [glyR, List.prod_ofFn]
  | k + 1, M, c => by
    rw [List.ofFn_succ, glyR, zipWith_ofFn, zipWith_ofFn, glyR_ofFn, glyR_ofFn]
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun δ _ => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc, sub_eq_add_neg]

/-- Glynn's sign sum for a fixed row-to-column map `f` factors over the rows. -/
theorem sign_sum_factor {n : Type*} [Fintype n] [DecidableEq n] (f : n → n) :
    (∑ δ : n → Bool, (∏ k, (sgn (δ k) : R)) * ∏ j, sgn (δ (f j))) =
      ∏ k, (1 + (-1) ^ (#{j | f j = k} + 1) : R) := by
  have hcomp (δ : n → Bool) :
      (∏ j, (sgn (δ (f j)) : R)) = ∏ k, sgn (δ k) ^ #{j | f j = k} := by
    rw [Finset.prod_comp (s := univ) (fun k => (sgn (δ k) : R)) f]
    refine Finset.prod_subset (subset_univ _) ?_
    intro k _ hk
    have : #{j | f j = k} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j _ hj; exact hk (mem_image.2 ⟨j, mem_univ _, hj⟩)
    simp [this]
  simp_rw [hcomp, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (b : Bool) => (sgn b : R) * sgn b ^ #{j | f j = k})]
  refine prod_congr rfl fun k _ => ?_
  simp [pow_succ, mul_comm]

theorem sign_factor_eval {n : Type*} [Fintype n] [DecidableEq n] (f : n → n) :
    (∏ k, (1 + (-1) ^ (#{j | f j = k} + 1) : R)) =
      if Function.Surjective f then 2 ^ Fintype.card n else 0 := by
  split_ifs with hs
  · have hb : Function.Injective f := Finite.injective_iff_surjective.2 hs
    have h1 : ∀ k, #{j | f j = k} = 1 := by
      intro k
      obtain ⟨j, hj⟩ := hs k
      rw [card_eq_one]; refine ⟨j, ?_⟩
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hb (h.trans hj.symm), fun h => h ▸ hj⟩
    simp only [h1]; norm_num [Finset.card_univ]
  · simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨k, hk⟩ := hs
    have h0 : #{j | f j = k} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro j _ hj; exact hk j hj
    exact prod_eq_zero (mem_univ k) (by simp [h0])

/-- Division-free Glynn expansion over a commutative ring. -/
theorem glynn_division_free {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (2 : R) ^ Fintype.card n * A.permanent =
      ∑ δ : n → Bool, (∏ k, (sgn (δ k) : R)) * ∏ j, ∑ i, sgn (δ i) * A i j := by
  have hexp (δ : n → Bool) :
      (∏ j, ∑ i, (sgn (δ i) : R) * A i j) = ∑ f : n → n, ∏ j, sgn (δ (f j)) * A (f j) j :=
    Fintype.prod_sum (fun j i => (sgn (δ i) : R) * A i j)
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  have hterm (f : n → n) :
      (∑ δ : n → Bool, (∏ k, (sgn (δ k) : R)) * ∏ j, sgn (δ (f j)) * A (f j) j) =
        (if Function.Surjective f then 2 ^ Fintype.card n else 0) * ∏ j, A (f j) j := by
    simp_rw [prod_mul_distrib, ← mul_assoc]
    rw [← sum_mul, sign_sum_factor, sign_factor_eval]
  simp_rw [hterm, ite_mul, zero_mul]
  rw [← sum_filter, permanent, mul_sum]
  symm
  refine sum_bij' (fun f hf => Equiv.ofBijective f
      ⟨Finite.injective_iff_surjective.2 (mem_filter.1 hf).2, (mem_filter.1 hf).2⟩)
    (fun σ _ => (σ : n → n)) (fun _ _ => mem_univ _)
    (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.surjective⟩)
    (fun _ _ => rfl) (fun _ _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl)

/-- The Glynn recursion from the zero vector computes `2^n · perm`. -/
theorem glyR_zero_eq_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    glyR (List.ofFn fun i => List.ofFn fun j => M i j) (List.ofFn fun (_ : Fin n) => (0 : R)) =
      2 ^ n * M.permanent := by
  rw [glyR_ofFn (fun i j => M i j) (fun _ => 0)]
  have := glynn_division_free M
  rw [Fintype.card_fin] at this
  rw [this]
  simp

end Generic

/-! ## Evaluation `ℤ[ω] → ℂ` -/

/-- The primitive cube root of unity `ω = -1/2 + (√3/2) i`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem omega_sq_add : ω ^ 2 + ω + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith [h3]

/-- `(u, v) ↦ u + v ω`. -/
noncomputable def toC (z : E) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * ω

lemma toC_eAdd (x y : E) : toC (eAdd x y) = toC x + toC y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [eAdd, toC]; push_cast; ring

lemma toC_eSub (x y : E) : toC (eSub x y) = toC x - toC y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [eSub, toC]; push_cast; ring

lemma toC_eMul (x y : E) : toC (eMul x y) = toC x * toC y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [eMul, toC]; push_cast
  linear_combination (-(b : ℂ) * d) * omega_sq_add

lemma toC_eProd (c : List E) : toC (eProd c) = (c.map toC).prod := by
  induction c with
  | nil => simp [eProd, toC]
  | cons x xs ih => simp [eProd, toC_eMul, ih]

lemma map_zipWith_hom (f : E → E → E) (g : ℂ → ℂ → ℂ) (h : ∀ x y, toC (f x y) = g (toC x) (toC y))
    (c r : List E) : (List.zipWith f c r).map toC = List.zipWith g (c.map toC) (r.map toC) := by
  rw [List.map_zipWith, List.zipWith_map]
  simp [h]

theorem toC_gly : ∀ (rows : List (List E)) (c : List E),
    toC (gly rows c) = glyR (rows.map (List.map toC)) (c.map toC)
  | [], c => by simp [gly, glyR, toC_eProd]
  | r :: rs, c => by
    simp only [gly, glyR, List.map_cons, toC_eSub, toC_gly rs]
    rw [map_zipWith_hom eAdd (· + ·) toC_eAdd, map_zipWith_hom eSub (· - ·) toC_eSub]

/-- The bridge: the kernel-checkable `gly` on a formula's rows computes `2^15 · perm` of the
complex matrix obtained by evaluating the formula at `ω`. -/
theorem gly_rowsOf (f : Nat → Nat → E) :
    toC (gly (rowsOf f) zero15) =
      2 ^ 15 * (Matrix.of fun (i j : Fin 15) => toC (f i j)).permanent := by
  have h1 : (rowsOf f).map (List.map toC) =
      List.ofFn fun i => List.ofFn fun j => (Matrix.of fun (i j : Fin 15) => toC (f i j)) i j := by
    simp [rowsOf]
  have h2 : zero15.map toC = List.ofFn fun (_ : Fin 15) => (0 : ℂ) := by
    rw [zero15, List.map_replicate, List.ofFn_const]
    simp [toC]
  rw [toC_gly, h1, h2, glyR_zero_eq_permanent]

/-! ## Splitting the recursion -/

theorem glyWith_eq (leaf : List E → E) (rest : List (List E)) :
    ∀ (pre : List (List E)) (c : List E), (∀ c' ∈ reach pre c, leaf c' = gly rest c') →
      glyWith leaf pre c = gly (pre ++ rest) c
  | [], c, h => by simpa [glyWith, reach] using h c (by simp [reach])
  | r :: rs, c, h => by
    simp only [reach, List.mem_append] at h
    simp only [glyWith, List.cons_append, gly]
    rw [glyWith_eq leaf rest rs _ fun c' hc' => h c' (Or.inl hc'),
      glyWith_eq leaf rest rs _ fun c' hc' => h c' (Or.inr hc')]

theorem tableLeaf_eq (T : List (List E × E)) (rest : List (List E))
    (hT : ∀ p ∈ T, gly rest p.1 = p.2) (c : List E) (hc : c ∈ T.map Prod.fst) :
    tableLeaf T c = gly rest c := by
  unfold tableLeaf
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

end BosonBunching
