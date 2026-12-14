import BosonBunching.BosonBunchingStatement
import BosonBunching.BosonBunchingPermanents

/-!
# Three non-orthogonal sets of photons bunch anomalously — proof

Proves `ThreeSetAnomalousBunching` and `Ineq13FailsForThreeSets` of
`BosonBunchingStatement` (arXiv:2601.13792, §III.B.5 after (24), and §V).

The witness (checked here):
* interferometer `Uw`: any `15 × 15` unitary whose output rows `0`, `1` are
  `row0 x = a_x / √57` and `row1 x = b_x ω^(j_x) / √57` (they are orthonormal, `row0_norm`,
  `row1_norm`, `row01_orth`, so a unitary completion exists, `exists_unitary_rows`);
  photon `x = 5 j + p` enters input mode `x`, `(a_p, b_p) ∈ (3,2), (2,3), (2,1), (1,2), (1,1)`;
* detection set `κw = {0, 1}`;
* internal states `chi s = ((1 + ω^(2s))/2, (1 - ω^(2s))/2)`, `s = 0, 1, 2` (unit vectors,
  pairwise overlap `(1 + ω^(s-t))/2` of modulus `1/2`), photon `x` in state `chi ⌊x/5⌋`.
Then `57 H = Ae`, `2 S = Fe`, `114 (H ⊙ S) = Me` entrywise, so
`P_three = perm Me / 114^15 = 446960524398207318005760 / 114^15` and
`P_identical = perm Ae / 57^15 = 13589411670045388800 / 57^15
            = 445297841604047300198400 / 114^15`,
a relative excess of `1662682794160017807360 / 445297841604047300198400 ≈ 0.37339 %`.
-/

namespace BosonBunching

open Matrix
open scoped ComplexOrder

/-! ## Facts about `ω` -/

theorem omega_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * omega_sq_add

theorem star_omega : star ω = ω ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_two, Complex.conj_re, Complex.conj_im] <;> nlinarith [h3]

theorem omega_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega_cube, one_pow, one_mul]

theorem toC_wpow (k : ℕ) : toC (wpow k) = ω ^ k := by
  rw [omega_pow_mod]
  obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  · simp [wpow, h, toC]
  · simp [wpow, h, toC]
  · simp only [wpow, h, toC]
    push_cast
    linear_combination (-1 : ℂ) * omega_sq_add

theorem star_omega_pow (k : ℕ) : star (ω ^ k) = ω ^ (2 * k) := by
  rw [star_pow, star_omega, ← pow_mul]

theorem toC_int (a : ℤ) : toC (a, 0) = (a : ℂ) := by simp [toC]

/-! ## Two orthonormal rows extend to a unitary -/

/-- Any two orthonormal vectors of `ℂ¹⁵` are rows `0` and `1` of a `15 × 15` unitary. -/
theorem exists_unitary_rows (u v : Fin 15 → ℂ) (huu : ∑ x, star (u x) * u x = 1)
    (hvv : ∑ x, star (v x) * v x = 1) (huv : ∑ x, star (u x) * v x = 0) :
    ∃ U : Matrix (Fin 15) (Fin 15) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧ U 0 = u ∧ U 1 = v := by
  let w : Fin 15 → EuclideanSpace ℂ (Fin 15) :=
    fun k => if k = 0 then WithLp.toLp 2 u else WithLp.toLp 2 v
  have hin : ∀ a b : Fin 15 → ℂ,
      inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin 15)) (WithLp.toLp 2 b) =
        ∑ x, star (a x) * b x := by
    intro a b
    simp [PiLp.inner_apply, mul_comm]
  have hvu : ∑ x, star (v x) * u x = 0 := by
    have := congrArg star huv
    simp only [star_sum, star_mul, star_star, star_zero] at this
    simpa [mul_comm] using this
  have hon : Orthonormal ℂ (({0, 1} : Set (Fin 15)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    show inner ℂ (w i) (w j) = _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · show inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 15)) (WithLp.toLp 2 u) = _
      rw [hin, huu]; simp
    · show inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 15)) (WithLp.toLp 2 v) = _
      rw [hin, huv]; simp
    · show inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 15)) (WithLp.toLp 2 u) = _
      rw [hin, hvu]; simp
    · show inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 15)) (WithLp.toLp 2 v) = _
      rw [hin, hvv]; simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hon
  refine ⟨Matrix.of fun k x => b k x, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext k l
    have h := b.inner_eq_ite l k
    rw [PiLp.inner_apply] at h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [RCLike.inner_apply] at h
    refine h.trans ?_
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  · funext x
    have := hb 0 (by simp)
    simp [this, w]
  · funext x
    have := hb 1 (by simp)
    simp [this, w]

/-! ## The witness -/

/-- `√57` as a complex number. -/
noncomputable def s57 : ℂ := (Real.sqrt 57 : ℂ)

theorem s57_mul_self : s57 * s57 = 57 := by
  rw [s57, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem star_s57 : star s57 = s57 := by simp [s57]

theorem s57_ne_zero : s57 ≠ 0 := by
  intro h; have := s57_mul_self; rw [h] at this; norm_num at this

/-- Output row `0` of the interferometer on the 15 input modes: `a_x / √57`. -/
noncomputable def row0 (x : Fin 15) : ℂ := (pairA (x.val % 5) : ℂ) / s57

/-- Output row `1`: `b_x ω^(j_x) / √57`, `j_x = ⌊x / 5⌋`. -/
noncomputable def row1 (x : Fin 15) : ℂ := (pairB (x.val % 5) : ℂ) * ω ^ (x.val / 5) / s57

theorem omega_ne_zero : ω ≠ 0 := by
  intro h; have := omega_cube; rw [h] at this; norm_num at this

theorem row_sum_aux (f : ℕ → ℂ) : ∑ x : Fin 15, f x.val = ∑ i ∈ Finset.range 15, f i :=
  Fin.sum_univ_eq_sum_range f 15

theorem row0_norm : ∑ x, star (row0 x) * row0 x = 1 := by
  simp only [row0, star_div₀, star_s57, star_intCast]
  rw [row_sum_aux (fun i => (pairA (i % 5) : ℂ) / s57 * ((pairA (i % 5) : ℂ) / s57))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pairA]
  field_simp [s57_ne_zero]
  rw [show s57 ^ 2 = s57 * s57 from pow_two s57, s57_mul_self]; norm_num

theorem row1_norm : ∑ x, star (row1 x) * row1 x = 1 := by
  have hw : star ω * ω = 1 := by rw [star_omega, ← pow_succ, omega_cube]
  have key : ∀ x : Fin 15, star (row1 x) * row1 x = (pairB (x.val % 5) : ℂ) ^ 2 / 57 := by
    intro x
    simp only [row1, star_div₀, star_mul', star_s57, star_pow, star_intCast]
    have : star ω ^ (x.val / 5) * ω ^ (x.val / 5) = 1 := by rw [← mul_pow, hw, one_pow]
    field_simp [s57_ne_zero]
    rw [← s57_mul_self]
    linear_combination ((pairB (x.val % 5) : ℂ) ^ 2 * (s57 * s57)) * this
  simp only [key]
  rw [row_sum_aux (fun i => (pairB (i % 5) : ℂ) ^ 2 / 57)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pairB]

theorem row01_orth : ∑ x, star (row0 x) * row1 x = 0 := by
  simp only [row0, row1, star_div₀, star_s57, star_intCast]
  rw [row_sum_aux (fun i => (pairA (i % 5) : ℂ) / s57 * ((pairB (i % 5) : ℂ) * ω ^ (i / 5) / s57))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pairA, pairB]
  field_simp [s57_ne_zero]
  linear_combination 17 * omega_sq_add

/-- Three internal states (planar trine, up to a common unitary):
`χ_s = ((1 + ω^(2s)) / 2, (1 - ω^(2s)) / 2)`. -/
noncomputable def chi (s : Fin 3) : Fin 2 → ℂ :=
  ![(1 + ω ^ (2 * s.val)) / 2, (1 - ω ^ (2 * s.val)) / 2]

theorem overlap_chi (s t : Fin 3) :
    overlap (chi s) (chi t) = (1 + ω ^ (s.val + 2 * t.val)) / 2 := by
  have h4 : ω ^ (4 * s.val + 2 * t.val) = ω ^ (s.val + 2 * t.val) := by
    rw [show 4 * s.val + 2 * t.val = (s.val + 2 * t.val) + 3 * s.val by ring, pow_add, pow_mul,
      omega_cube, one_pow, mul_one]
  simp only [overlap, chi, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_div₀, star_add, star_sub, star_one, star_omega_pow]
  rw [← h4]
  have : (star (2 : ℂ)) = 2 := by simp
  rw [this]
  ring_nf

theorem norm_one_add_omega : ‖1 + ω‖ = 1 := by
  have h : 1 + ω = -(ω ^ 2) := by linear_combination omega_sq_add
  have hn : ‖ω‖ = 1 := by
    have h3 : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, omega_cube, norm_one]
    have h0 : 0 ≤ ‖ω‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ω‖ - 1), sq_nonneg (‖ω‖ + 1)]
  rw [h, norm_neg, norm_pow, hn]; norm_num

theorem norm_one_add_omega_sq : ‖1 + ω ^ 2‖ = 1 := by
  have h : 1 + ω ^ 2 = -ω := by linear_combination omega_sq_add
  have hn : ‖ω‖ = 1 := by
    have h3 : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, omega_cube, norm_one]
    have h0 : 0 ≤ ‖ω‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ω‖ - 1), sq_nonneg (‖ω‖ + 1)]
  rw [h, norm_neg, hn]

theorem chi_overlap_norm (s t : Fin 3) (hst : s ≠ t) : ‖overlap (chi s) (chi t)‖ = 1 / 2 := by
  rw [overlap_chi]
  fin_cases s <;> fin_cases t <;> simp at hst
  all_goals first
    | (norm_num; first | exact norm_one_add_omega | exact norm_one_add_omega_sq)
    | (rw [omega_pow_mod]; norm_num; first | exact norm_one_add_omega | exact norm_one_add_omega_sq)

theorem normSq_sum_eq_overlap {d : ℕ} (ψ : Fin d → ℂ) :
    ((∑ a, Complex.normSq (ψ a) : ℝ) : ℂ) = overlap ψ ψ := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]; rfl

theorem chi_unit (s : Fin 3) : IsUnitVector (chi s) := by
  have h : overlap (chi s) (chi s) = 1 := by
    rw [overlap_chi, show s.val + 2 * s.val = 3 * s.val by ring, pow_mul, omega_cube, one_pow]
    norm_num
  unfold IsUnitVector
  exact_mod_cast (normSq_sum_eq_overlap (chi s)).trans h

/-- Photon `x` (input mode `x`) carries state `χ_(⌊x/5⌋)`: five photons per state. -/
def grp (x : Fin 15) : Fin 3 := ⟨x.val / 5, by omega⟩

theorem grp_fiber (s : Fin 3) : (Finset.univ.filter fun i => grp i = s).card = 5 := by
  revert s; decide

/-! ### The Gram matrices -/

theorem toC_Ae (x y : ℕ) :
    toC (Ae x y) = (pairA (x % 5) * pairA (y % 5) : ℂ) +
      (pairB (x % 5) * pairB (y % 5) : ℂ) * ω ^ (y / 5 + 2 * (x / 5)) := by
  simp only [Ae, toC_eAdd, toC_eMul, toC_int, toC_wpow]; push_cast; ring

theorem toC_Fe (x y : ℕ) : toC (Fe x y) = 1 + ω ^ (x / 5 + 2 * (y / 5)) := by
  simp only [Fe, toC_eAdd, toC_int, toC_wpow]; push_cast; ring

theorem toC_Me (x y : ℕ) : toC (Me x y) = toC (Ae x y) * toC (Fe x y) := toC_eMul _ _

/-- A unitary with rows `row0`, `row1`. -/
theorem exists_witness_unitary :
    ∃ U : Matrix (Fin 15) (Fin 15) ℂ, U ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧ U 0 = row0 ∧ U 1 = row1 :=
  exists_unitary_rows row0 row1 row0_norm row1_norm row01_orth

/-- The interferometer of the witness (any unitary completion of `row0`, `row1`). -/
noncomputable def Uw : Matrix (Fin 15) (Fin 15) ℂ := Classical.choose exists_witness_unitary

theorem Uw_spec : Uw ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧ Uw 0 = row0 ∧ Uw 1 = row1 :=
  Classical.choose_spec exists_witness_unitary

/-- The detection set: output modes `0` and `1`. -/
def κw : Finset (Fin 15) := {0, 1}

theorem bunchingMatrix_witness :
    bunchingMatrix le_rfl Uw κw = (57 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 15) => toC (Ae x y) := by
  ext x y
  simp only [bunchingMatrix, κw, Fin.castLE_refl, Finset.sum_pair (show (0 : Fin 15) ≠ 1 by decide),
    Uw_spec.2.1, Uw_spec.2.2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, toC_Ae]
  simp only [row0, row1, star_div₀, star_mul', star_s57, star_intCast, star_omega_pow]
  have h : ω ^ (2 * (x.val / 5)) * ω ^ (y.val / 5) = ω ^ (y.val / 5 + 2 * (x.val / 5)) := by
    rw [← pow_add, add_comm]
  field_simp [s57_ne_zero]
  rw [← h, show s57 ^ 2 = s57 * s57 from pow_two s57, s57_mul_self]
  ring

theorem distinguishabilityMatrix_witness :
    distinguishabilityMatrix (fun x => chi (grp x)) =
      (2 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 15) => toC (Fe x y) := by
  ext x y
  simp only [distinguishabilityMatrix, overlap_chi, grp, toC_Fe, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  ring

theorem hadamard_witness :
    bunchingMatrix le_rfl Uw κw ⊙ distinguishabilityMatrix (fun x => chi (grp x)) =
      (114 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 15) => toC (Me x y) := by
  rw [bunchingMatrix_witness, distinguishabilityMatrix_witness]
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, toC_Me]
  norm_num
  ring

/-- Reduction of the physical statement to the two integer permanents. -/
theorem threeSetAnomalousBunching_of
    (hA : (Matrix.of fun (i j : Fin 15) => toC (Ae i j)).permanent = (13589411670045388800 : ℂ))
    (hM : (Matrix.of fun (i j : Fin 15) => toC (Me i j)).permanent =
      (446960524398207318005760 : ℂ)) :
    bunchingProbability le_rfl Uw κw (fun _ => chi 0) =
        (((57 : ℝ)⁻¹ ^ 15 * 13589411670045388800 : ℝ) : ℂ) ∧
      bunchingProbability le_rfl Uw κw (fun x => chi (grp x)) =
        (((114 : ℝ)⁻¹ ^ 15 * 446960524398207318005760 : ℝ) : ℂ) := by
  constructor
  · rw [bunchingProbability_identical le_rfl Uw κw (chi 0) (chi_unit 0), bunchingMatrix_witness,
      Matrix.permanent_smul, hA, Fintype.card_fin]
    push_cast; ring
  · rw [bunchingProbability, hadamard_witness, Matrix.permanent_smul, hM, Fintype.card_fin]
    push_cast; ring

/-- `H` of (3) is positive semidefinite Hermitian: `H = Bᴴ B`, `B` the rows `κ` of `U`
restricted to the occupied input columns. -/
theorem bunchingMatrix_posSemidef {m n : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (κ : Finset (Fin m)) : (bunchingMatrix hnm U κ).PosSemidef := by
  let B : Matrix κ (Fin n) ℂ := Matrix.of fun k i => U k (Fin.castLE hnm i)
  have h : bunchingMatrix hnm U κ = Bᴴ * B := by
    ext i j
    simp only [bunchingMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply]
    exact (Finset.sum_coe_sort κ fun k => star (U k (Fin.castLE hnm i)) * U k (Fin.castLE hnm j)).symm
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem threeSetAnomalousBunching_of_permanents
    (hA : (Matrix.of fun (i j : Fin 15) => toC (Ae i j)).permanent = (13589411670045388800 : ℂ))
    (hM : (Matrix.of fun (i j : Fin 15) => toC (Me i j)).permanent =
      (446960524398207318005760 : ℂ)) :
    ThreeSetAnomalousBunching := by
  obtain ⟨h1, h2⟩ := threeSetAnomalousBunching_of hA hM
  exact ⟨Uw, κw, chi, grp, Uw_spec.1, by decide, chi_unit, chi_overlap_norm, grp_fiber, _, _, h1,
    h2, by norm_num⟩

theorem ineq13FailsForThreeSets_of_permanents
    (hA : (Matrix.of fun (i j : Fin 15) => toC (Ae i j)).permanent = (13589411670045388800 : ℂ))
    (hM : (Matrix.of fun (i j : Fin 15) => toC (Me i j)).permanent =
      (446960524398207318005760 : ℂ)) :
    Ineq13FailsForThreeSets := by
  obtain ⟨h1, h2⟩ := threeSetAnomalousBunching_of hA hM
  rw [bunchingProbability_identical le_rfl Uw κw (chi 0) (chi_unit 0)] at h1
  refine ⟨chi, grp, chi_unit, chi_overlap_norm, grp_fiber, Uw, κw, Uw_spec.1,
    bunchingMatrix_posSemidef le_rfl Uw κw, ?_⟩
  change ¬ ((bunchingProbability le_rfl Uw κw fun x => chi (grp x)).re ≤ _)
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  norm_num

/-! ## The theorems -/

/-- **Main theorem.** The paper's three-set question has a negative answer: 15 photons, five
in each of three pairwise non-orthogonal internal states, bunch into two output modes of a
15-mode interferometer with strictly larger probability than 15 indistinguishable photons. -/
theorem threeSetAnomalousBunching : ThreeSetAnomalousBunching :=
  threeSetAnomalousBunching_of_permanents permanent_Ae permanent_Me

/-- Inequality (13) of the paper fails for a three-set distinguishability matrix. -/
theorem ineq13FailsForThreeSets : Ineq13FailsForThreeSets :=
  ineq13FailsForThreeSets_of_permanents permanent_Ae permanent_Me

/-- The two probabilities exactly. -/
theorem witness_probabilities :
    bunchingProbability le_rfl Uw κw (fun _ => chi 0) =
        (((57 : ℝ)⁻¹ ^ 15 * 13589411670045388800 : ℝ) : ℂ) ∧
      bunchingProbability le_rfl Uw κw (fun x => chi (grp x)) =
        (((114 : ℝ)⁻¹ ^ 15 * 446960524398207318005760 : ℝ) : ℂ) :=
  threeSetAnomalousBunching_of permanent_Ae permanent_Me

/-- Same denominator `114^15`: `2^15 · 13589411670045388800 = 445297841604047300198400`. -/
theorem witness_probabilities_common_denominator :
    ((57 : ℝ)⁻¹ ^ 15 * 13589411670045388800 = 445297841604047300198400 / 114 ^ 15) ∧
      ((114 : ℝ)⁻¹ ^ 15 * 446960524398207318005760 = 446960524398207318005760 / 114 ^ 15) ∧
      (445297841604047300198400 : ℝ) < 446960524398207318005760 := by
  norm_num

end BosonBunching
