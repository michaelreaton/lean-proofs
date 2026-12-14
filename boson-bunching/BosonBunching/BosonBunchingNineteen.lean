import BosonBunching.BosonBunchingMain
import BosonBunching.BosonBunchingNineteenBridge
import BosonBunching.BosonBunchingNineteenChunkA00
import BosonBunching.BosonBunchingNineteenChunkA01
import BosonBunching.BosonBunchingNineteenChunkA02
import BosonBunching.BosonBunchingNineteenChunkA03
import BosonBunching.BosonBunchingNineteenChunkA04
import BosonBunching.BosonBunchingNineteenChunkA05
import BosonBunching.BosonBunchingNineteenChunkA06
import BosonBunching.BosonBunchingNineteenChunkA07
import BosonBunching.BosonBunchingNineteenChunkA08
import BosonBunching.BosonBunchingNineteenChunkA09
import BosonBunching.BosonBunchingNineteenChunkM00
import BosonBunching.BosonBunchingNineteenChunkM01
import BosonBunching.BosonBunchingNineteenChunkM02
import BosonBunching.BosonBunchingNineteenChunkM03
import BosonBunching.BosonBunchingNineteenChunkM04
import BosonBunching.BosonBunchingNineteenChunkM05
import BosonBunching.BosonBunchingNineteenChunkM06
import BosonBunching.BosonBunchingNineteenChunkM07
import BosonBunching.BosonBunchingNineteenChunkM08
import BosonBunching.BosonBunchingNineteenChunkM09

/-!
# Anomalous bunching with three sets and all overlaps positive (19 photons)

Stricter reading of the three-set question of arXiv:2601.13792 (§III.B.5 after (24), §V):
all three overlaps `⟨χ|η⟩ = 4/5`, `⟨η|µ⟩ = 4/5`, `⟨χ|µ⟩ = 7/25` real and positive (the
15-photon witness of `BosonBunchingMain` has overlap moduli `1/2` with a negative triple
product, which no gauge removes). The witness, checked here:
19 photons in the first 19 inputs of a 20-mode interferometer (input 20 in vacuum, as in the
paper's Fig. 1 setting `n ≤ m`), six photons in `(4, -3)/5`, seven in `(1, 0)`, six in
`(4, 3)/5`, two observed outputs.
`P_three = perm (Me19) / 6850^19`, `P_identical = perm (Ae19) / 274^19`; relative excess
`≈ 4.2506 %`.

The permanents: Glynn recursion over `ℤ[i]`; the first 11 rows are run breadth-first with
equal column-sum vectors merged (identical photons make them coincide: 100 vectors), the
remaining 8 rows from each vector are checked by `decide +kernel` in
`BosonBunchingNineteenChunkA00` … `M09`; `glyG_assemble` puts them together.
-/

namespace BosonBunching

open Matrix
open scoped ComplexOrder

/-- **Statement (stricter reading).** Three sets with all pairwise overlaps real and positive
(`4/5, 4/5, 7/25`) bunch anomalously: 19 photons, each of the three states used, in a 20-mode
interferometer with one vacuum input, two observed output modes. -/
def PositiveOverlapAnomalousBunching : Prop :=
  ∃ (U : Matrix (Fin 20) (Fin 20) ℂ) (κ : Finset (Fin 20)) (χ : Fin 3 → Fin 2 → ℂ)
    (g : Fin 19 → Fin 3),
    U ∈ Matrix.unitaryGroup (Fin 20) ℂ ∧ κ.card = 2 ∧
    (∀ s, IsUnitVector (χ s)) ∧
    overlap (χ 0) (χ 1) = 4 / 5 ∧ overlap (χ 1) (χ 2) = 4 / 5 ∧ overlap (χ 0) (χ 2) = 7 / 25 ∧
    (∀ s, 0 < (Finset.univ.filter fun i => g i = s).card) ∧
    ∃ p q : ℝ,
      bunchingProbability (by norm_num : 19 ≤ 20) U κ (fun _ => χ 0) = p ∧
      bunchingProbability (by norm_num : 19 ≤ 20) U κ (fun i => χ (g i)) = q ∧
      p < q


open Matrix
open scoped ComplexOrder

/-- Two orthonormal vectors of `ℂ^m` are rows `i₀ ≠ i₁` of an `m × m` unitary. -/
theorem exists_unitary_two_rows {m : ℕ} (i₀ i₁ : Fin m) (hne : i₀ ≠ i₁) (u v : Fin m → ℂ)
    (huu : ∑ x, star (u x) * u x = 1) (hvv : ∑ x, star (v x) * v x = 1)
    (huv : ∑ x, star (u x) * v x = 0) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ U i₀ = u ∧ U i₁ = v := by
  let w : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun k => if k = i₀ then WithLp.toLp 2 u else WithLp.toLp 2 v
  have hin : ∀ a b : Fin m → ℂ,
      inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin m)) (WithLp.toLp 2 b) =
        ∑ x, star (a x) * b x := by
    intro a b
    simp [PiLp.inner_apply, mul_comm]
  have hvu : ∑ x, star (v x) * u x = 0 := by
    have := congrArg star huv
    simp only [star_sum, star_mul, star_star, star_zero] at this
    simpa [mul_comm] using this
  have hw0 : w i₀ = WithLp.toLp 2 u := by simp [w]
  have hw1 : w i₁ = WithLp.toLp 2 v := by simp [w, Ne.symm hne]
  have hon : Orthonormal ℂ (({i₀, i₁} : Set (Fin m)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    show inner ℂ (w i) (w j) = _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [hw0, hin, huu]; simp
    · rw [hw0, hw1, hin, huv]; simp [hne]
    · rw [hw0, hw1, hin, hvu]; simp [Ne.symm hne]
    · rw [hw1, hin, hvv]; simp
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
    have := hb i₀ (by simp)
    simp [this, hw0]
  · funext x
    have := hb i₁ (by simp)
    simp [this, hw1]

/-! ## The 19-photon witness -/

noncomputable def s274 : ℂ := (Real.sqrt 274 : ℂ)

theorem s274_mul_self : s274 * s274 = 274 := by
  rw [s274, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem star_s274 : star s274 = s274 := by simp [s274]

theorem s274_ne_zero : s274 ≠ 0 := by
  intro h; have := s274_mul_self; rw [h] at this; norm_num at this

/-- Unnormalised output rows on the 20 input modes; input mode `19` is the vacuum input. -/
def rowE0 (x : Fin 20) : G := if x.val < 19 then u19 x.val else (1, 2)
def rowE1 (x : Fin 20) : G := if x.val < 19 then v19 x.val else (1, 2)

noncomputable def r19a (x : Fin 20) : ℂ := toCI (rowE0 x) / s274
noncomputable def r19b (x : Fin 20) : ℂ := toCI (rowE1 x) / s274

/-- Sum of a `Fin 20`-indexed family in `ℤ[i]`. -/
def gSum20 (f : Fin 20 → G) : G := (List.ofFn f).foldr gAdd (0, 0)

lemma toCI_foldr (l : List G) : toCI (l.foldr gAdd (0, 0)) = (l.map toCI).sum := by
  induction l with
  | nil => simp [toCI]
  | cons x xs ih => simp [toCI_gAdd, ih]

lemma toCI_gSum20 (f : Fin 20 → G) : toCI (gSum20 f) = ∑ x, toCI (f x) := by
  rw [gSum20, toCI_foldr, List.map_ofFn, List.sum_ofFn]; rfl

lemma star_div_mul_div (a b : G) :
    star (toCI a / s274) * (toCI b / s274) = toCI (gMul (gConj a) b) / 274 := by
  rw [star_div₀, star_s274, toCI_gMul, toCI_gConj, ← s274_mul_self]
  field_simp

lemma rows19_inner (e f : Fin 20 → G) (v : G)
    (hv : gSum20 (fun x => gMul (gConj (e x)) (f x)) = v) :
    ∑ x, star (toCI (e x) / s274) * (toCI (f x) / s274) = toCI v / 274 := by
  simp only [star_div_mul_div]
  rw [← Finset.sum_div, ← toCI_gSum20, hv]

theorem r19a_norm : ∑ x, star (r19a x) * r19a x = 1 := by
  rw [show (∑ x, star (r19a x) * r19a x) = toCI (274, 0) / 274 from
    rows19_inner rowE0 rowE0 _ (by decide +kernel)]
  simp [toCI]

theorem r19b_norm : ∑ x, star (r19b x) * r19b x = 1 := by
  rw [show (∑ x, star (r19b x) * r19b x) = toCI (274, 0) / 274 from
    rows19_inner rowE1 rowE1 _ (by decide +kernel)]
  simp [toCI]

theorem r19_orth : ∑ x, star (r19a x) * r19b x = 0 := by
  rw [show (∑ x, star (r19a x) * r19b x) = toCI (0, 0) / 274 from
    rows19_inner rowE0 rowE1 _ (by decide +kernel)]
  simp [toCI]

theorem exists_witness19_unitary :
    ∃ U : Matrix (Fin 20) (Fin 20) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 20) ℂ ∧ U 0 = r19a ∧ U 1 = r19b :=
  exists_unitary_two_rows 0 1 (by decide) r19a r19b r19a_norm r19b_norm r19_orth

/-- The 20-mode interferometer of the 19-photon witness. -/
noncomputable def U19 : Matrix (Fin 20) (Fin 20) ℂ := Classical.choose exists_witness19_unitary

theorem U19_spec : U19 ∈ Matrix.unitaryGroup (Fin 20) ℂ ∧ U19 0 = r19a ∧ U19 1 = r19b :=
  Classical.choose_spec exists_witness19_unitary

def κ19 : Finset (Fin 20) := {0, 1}

theorem h1920 : 19 ≤ 20 := by norm_num

theorem bunchingMatrix_19 :
    bunchingMatrix h1920 U19 κ19 = (274 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 19) => toCI (Ae19 x y) := by
  ext x y
  have hx : (x : ℕ) < 19 := x.isLt
  have hy : (y : ℕ) < 19 := y.isLt
  simp only [bunchingMatrix, κ19, Finset.sum_pair (show (0 : Fin 20) ≠ 1 by decide),
    U19_spec.2.1, U19_spec.2.2, r19a, r19b, star_div_mul_div, rowE0, rowE1, hx, hy, ite_true,
    Fin.val_castLE, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Ae19, toCI_gAdd]
  ring

/-- Internal states: index `t = 0, 1, 2` is `s = t - 1 = -1, 0, 1`:
`(4, -3)/5`, `(1, 0)`, `(4, 3)/5`. -/
noncomputable def chi19 (t : Fin 3) : Fin 2 → ℂ :=
  ![((st19 ((t.val : ℤ) - 1)).1 : ℂ) / 5, ((st19 ((t.val : ℤ) - 1)).2 : ℂ) / 5]

/-- Photon `x` carries state index `s_x + 1`. -/
def g19 (x : Fin 19) : Fin 3 := ⟨(s19 x.val + 1).toNat % 3, Nat.mod_lt _ (by norm_num)⟩

theorem g19_spec : ∀ x : Fin 19, ((g19 x).val : ℤ) - 1 = s19 x.val := by decide +kernel

theorem g19_fibers : (Finset.univ.filter fun i => g19 i = 0).card = 6 ∧
    (Finset.univ.filter fun i => g19 i = 1).card = 7 ∧
    (Finset.univ.filter fun i => g19 i = 2).card = 6 := by decide +kernel

theorem overlap_chi19 (t t' : Fin 3) :
    overlap (chi19 t) (chi19 t') =
      (((st19 ((t.val : ℤ) - 1)).1 * (st19 ((t'.val : ℤ) - 1)).1 +
        (st19 ((t.val : ℤ) - 1)).2 * (st19 ((t'.val : ℤ) - 1)).2 : ℤ) : ℂ) / 25 := by
  simp only [overlap, chi19, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_div₀, star_intCast]
  push_cast
  have : star (5 : ℂ) = 5 := by simp
  rw [this]; ring

theorem chi19_values :
    overlap (chi19 0) (chi19 1) = 4 / 5 ∧ overlap (chi19 1) (chi19 2) = 4 / 5 ∧
      overlap (chi19 0) (chi19 2) = 7 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [overlap_chi19] <;> norm_num [st19]

theorem chi19_unit (t : Fin 3) : IsUnitVector (chi19 t) := by
  have h : overlap (chi19 t) (chi19 t) = 1 := by
    rw [overlap_chi19]; fin_cases t <;> norm_num [st19]
  unfold IsUnitVector
  exact_mod_cast (normSq_sum_eq_overlap (chi19 t)).trans h

theorem distinguishability_19 :
    distinguishabilityMatrix (fun x => chi19 (g19 x)) =
      (25 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 19) => toCI (Fe19 x y) := by
  ext x y
  simp only [distinguishabilityMatrix, overlap_chi19, g19_spec, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fe19, toCI_int]
  ring

theorem hadamard_19 :
    bunchingMatrix h1920 U19 κ19 ⊙ distinguishabilityMatrix (fun x => chi19 (g19 x)) =
      (6850 : ℂ)⁻¹ • Matrix.of fun (x y : Fin 19) => toCI (Me19 x y) := by
  rw [bunchingMatrix_19, distinguishability_19]
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Me19,
    toCI_gMul]
  norm_num
  ring

theorem nineteen_of_permanents
    (hA : (Matrix.of fun (i j : Fin 19) => toCI (Ae19 i j)).permanent =
      (971276455593218260676294737920000000 : ℂ))
    (hM : (Matrix.of fun (i j : Fin 19) => toCI (Me19 i j)).permanent =
      (368367761861316646942084178576651236638720000000000000000000000 : ℂ)) :
    bunchingProbability h1920 U19 κ19 (fun _ => chi19 0) =
        (((274 : ℝ)⁻¹ ^ 19 * 971276455593218260676294737920000000 : ℝ) : ℂ) ∧
      bunchingProbability h1920 U19 κ19 (fun x => chi19 (g19 x)) =
        (((6850 : ℝ)⁻¹ ^ 19 * 368367761861316646942084178576651236638720000000000000000000000 : ℝ)
          : ℂ) := by
  constructor
  · rw [bunchingProbability_identical h1920 U19 κ19 (chi19 0) (chi19_unit 0), bunchingMatrix_19,
      Matrix.permanent_smul, hA, Fintype.card_fin]
    push_cast; ring
  · rw [bunchingProbability, hadamard_19, Matrix.permanent_smul, hM, Fintype.card_fin]
    push_cast; ring


def table19A : List (List G × G) :=
  [(col19A000, val19A000),
   (col19A001, val19A001),
   (col19A002, val19A002),
   (col19A003, val19A003),
   (col19A004, val19A004),
   (col19A005, val19A005),
   (col19A006, val19A006),
   (col19A007, val19A007),
   (col19A008, val19A008),
   (col19A009, val19A009),
   (col19A010, val19A010),
   (col19A011, val19A011),
   (col19A012, val19A012),
   (col19A013, val19A013),
   (col19A014, val19A014),
   (col19A015, val19A015),
   (col19A016, val19A016),
   (col19A017, val19A017),
   (col19A018, val19A018),
   (col19A019, val19A019),
   (col19A020, val19A020),
   (col19A021, val19A021),
   (col19A022, val19A022),
   (col19A023, val19A023),
   (col19A024, val19A024),
   (col19A025, val19A025),
   (col19A026, val19A026),
   (col19A027, val19A027),
   (col19A028, val19A028),
   (col19A029, val19A029),
   (col19A030, val19A030),
   (col19A031, val19A031),
   (col19A032, val19A032),
   (col19A033, val19A033),
   (col19A034, val19A034),
   (col19A035, val19A035),
   (col19A036, val19A036),
   (col19A037, val19A037),
   (col19A038, val19A038),
   (col19A039, val19A039),
   (col19A040, val19A040),
   (col19A041, val19A041),
   (col19A042, val19A042),
   (col19A043, val19A043),
   (col19A044, val19A044),
   (col19A045, val19A045),
   (col19A046, val19A046),
   (col19A047, val19A047),
   (col19A048, val19A048),
   (col19A049, val19A049),
   (col19A050, val19A050),
   (col19A051, val19A051),
   (col19A052, val19A052),
   (col19A053, val19A053),
   (col19A054, val19A054),
   (col19A055, val19A055),
   (col19A056, val19A056),
   (col19A057, val19A057),
   (col19A058, val19A058),
   (col19A059, val19A059),
   (col19A060, val19A060),
   (col19A061, val19A061),
   (col19A062, val19A062),
   (col19A063, val19A063),
   (col19A064, val19A064),
   (col19A065, val19A065),
   (col19A066, val19A066),
   (col19A067, val19A067),
   (col19A068, val19A068),
   (col19A069, val19A069),
   (col19A070, val19A070),
   (col19A071, val19A071),
   (col19A072, val19A072),
   (col19A073, val19A073),
   (col19A074, val19A074),
   (col19A075, val19A075),
   (col19A076, val19A076),
   (col19A077, val19A077),
   (col19A078, val19A078),
   (col19A079, val19A079),
   (col19A080, val19A080),
   (col19A081, val19A081),
   (col19A082, val19A082),
   (col19A083, val19A083),
   (col19A084, val19A084),
   (col19A085, val19A085),
   (col19A086, val19A086),
   (col19A087, val19A087),
   (col19A088, val19A088),
   (col19A089, val19A089),
   (col19A090, val19A090),
   (col19A091, val19A091),
   (col19A092, val19A092),
   (col19A093, val19A093),
   (col19A094, val19A094),
   (col19A095, val19A095),
   (col19A096, val19A096),
   (col19A097, val19A097),
   (col19A098, val19A098),
   (col19A099, val19A099)]

theorem table19A_spec : ∀ p ∈ table19A, glyG rest19A p.1 = p.2 := by
  simp only [table19A, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨chunk19A000, chunk19A001, chunk19A002, chunk19A003, chunk19A004, chunk19A005, chunk19A006, chunk19A007, chunk19A008, chunk19A009, chunk19A010, chunk19A011, chunk19A012, chunk19A013, chunk19A014, chunk19A015, chunk19A016, chunk19A017, chunk19A018, chunk19A019, chunk19A020, chunk19A021, chunk19A022, chunk19A023, chunk19A024, chunk19A025, chunk19A026, chunk19A027, chunk19A028, chunk19A029, chunk19A030, chunk19A031, chunk19A032, chunk19A033, chunk19A034, chunk19A035, chunk19A036, chunk19A037, chunk19A038, chunk19A039, chunk19A040, chunk19A041, chunk19A042, chunk19A043, chunk19A044, chunk19A045, chunk19A046, chunk19A047, chunk19A048, chunk19A049, chunk19A050, chunk19A051, chunk19A052, chunk19A053, chunk19A054, chunk19A055, chunk19A056, chunk19A057, chunk19A058, chunk19A059, chunk19A060, chunk19A061, chunk19A062, chunk19A063, chunk19A064, chunk19A065, chunk19A066, chunk19A067, chunk19A068, chunk19A069, chunk19A070, chunk19A071, chunk19A072, chunk19A073, chunk19A074, chunk19A075, chunk19A076, chunk19A077, chunk19A078, chunk19A079, chunk19A080, chunk19A081, chunk19A082, chunk19A083, chunk19A084, chunk19A085, chunk19A086, chunk19A087, chunk19A088, chunk19A089, chunk19A090, chunk19A091, chunk19A092, chunk19A093, chunk19A094, chunk19A095, chunk19A096, chunk19A097, chunk19A098, chunk19A099⟩

theorem gly19A_assembled :
    linSumG (tableLeafG table19A) (preLin ((rowsOf19 Ae19).take 11) [(1, zero19)]) =
        (509228590350057215453453215554600960000000, 0) ∧
      ∀ p ∈ preLin ((rowsOf19 Ae19).take 11) [(1, zero19)], p.2 ∈ table19A.map Prod.fst := by
  decide +kernel

theorem permanent_Ae19 :
    (Matrix.of fun (i j : Fin 19) => toCI (Ae19 i j)).permanent = (971276455593218260676294737920000000 : ℂ) := by
  have h := glyG_rowsOf19 Ae19
  rw [glyG_assemble (rowsOf19 Ae19) 11 rest19A rowsOf19_Ae_drop table19A table19A_spec _
    gly19A_assembled.1 gly19A_assembled.2] at h
  have h2 : toCI ((509228590350057215453453215554600960000000 : Int), (0 : Int)) = (2 : ℂ) ^ 19 * (971276455593218260676294737920000000 : ℂ) := by
    simp only [toCI]; push_cast; norm_num
  rw [h2] at h
  exact (mul_left_cancel₀ (pow_ne_zero 19 two_ne_zero) h).symm

def table19M : List (List G × G) :=
  [(col19M000, val19M000),
   (col19M001, val19M001),
   (col19M002, val19M002),
   (col19M003, val19M003),
   (col19M004, val19M004),
   (col19M005, val19M005),
   (col19M006, val19M006),
   (col19M007, val19M007),
   (col19M008, val19M008),
   (col19M009, val19M009),
   (col19M010, val19M010),
   (col19M011, val19M011),
   (col19M012, val19M012),
   (col19M013, val19M013),
   (col19M014, val19M014),
   (col19M015, val19M015),
   (col19M016, val19M016),
   (col19M017, val19M017),
   (col19M018, val19M018),
   (col19M019, val19M019),
   (col19M020, val19M020),
   (col19M021, val19M021),
   (col19M022, val19M022),
   (col19M023, val19M023),
   (col19M024, val19M024),
   (col19M025, val19M025),
   (col19M026, val19M026),
   (col19M027, val19M027),
   (col19M028, val19M028),
   (col19M029, val19M029),
   (col19M030, val19M030),
   (col19M031, val19M031),
   (col19M032, val19M032),
   (col19M033, val19M033),
   (col19M034, val19M034),
   (col19M035, val19M035),
   (col19M036, val19M036),
   (col19M037, val19M037),
   (col19M038, val19M038),
   (col19M039, val19M039),
   (col19M040, val19M040),
   (col19M041, val19M041),
   (col19M042, val19M042),
   (col19M043, val19M043),
   (col19M044, val19M044),
   (col19M045, val19M045),
   (col19M046, val19M046),
   (col19M047, val19M047),
   (col19M048, val19M048),
   (col19M049, val19M049),
   (col19M050, val19M050),
   (col19M051, val19M051),
   (col19M052, val19M052),
   (col19M053, val19M053),
   (col19M054, val19M054),
   (col19M055, val19M055),
   (col19M056, val19M056),
   (col19M057, val19M057),
   (col19M058, val19M058),
   (col19M059, val19M059),
   (col19M060, val19M060),
   (col19M061, val19M061),
   (col19M062, val19M062),
   (col19M063, val19M063),
   (col19M064, val19M064),
   (col19M065, val19M065),
   (col19M066, val19M066),
   (col19M067, val19M067),
   (col19M068, val19M068),
   (col19M069, val19M069),
   (col19M070, val19M070),
   (col19M071, val19M071),
   (col19M072, val19M072),
   (col19M073, val19M073),
   (col19M074, val19M074),
   (col19M075, val19M075),
   (col19M076, val19M076),
   (col19M077, val19M077),
   (col19M078, val19M078),
   (col19M079, val19M079),
   (col19M080, val19M080),
   (col19M081, val19M081),
   (col19M082, val19M082),
   (col19M083, val19M083),
   (col19M084, val19M084),
   (col19M085, val19M085),
   (col19M086, val19M086),
   (col19M087, val19M087),
   (col19M088, val19M088),
   (col19M089, val19M089),
   (col19M090, val19M090),
   (col19M091, val19M091),
   (col19M092, val19M092),
   (col19M093, val19M093),
   (col19M094, val19M094),
   (col19M095, val19M095),
   (col19M096, val19M096),
   (col19M097, val19M097),
   (col19M098, val19M098),
   (col19M099, val19M099)]

theorem table19M_spec : ∀ p ∈ table19M, glyG rest19M p.1 = p.2 := by
  simp only [table19M, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨chunk19M000, chunk19M001, chunk19M002, chunk19M003, chunk19M004, chunk19M005, chunk19M006, chunk19M007, chunk19M008, chunk19M009, chunk19M010, chunk19M011, chunk19M012, chunk19M013, chunk19M014, chunk19M015, chunk19M016, chunk19M017, chunk19M018, chunk19M019, chunk19M020, chunk19M021, chunk19M022, chunk19M023, chunk19M024, chunk19M025, chunk19M026, chunk19M027, chunk19M028, chunk19M029, chunk19M030, chunk19M031, chunk19M032, chunk19M033, chunk19M034, chunk19M035, chunk19M036, chunk19M037, chunk19M038, chunk19M039, chunk19M040, chunk19M041, chunk19M042, chunk19M043, chunk19M044, chunk19M045, chunk19M046, chunk19M047, chunk19M048, chunk19M049, chunk19M050, chunk19M051, chunk19M052, chunk19M053, chunk19M054, chunk19M055, chunk19M056, chunk19M057, chunk19M058, chunk19M059, chunk19M060, chunk19M061, chunk19M062, chunk19M063, chunk19M064, chunk19M065, chunk19M066, chunk19M067, chunk19M068, chunk19M069, chunk19M070, chunk19M071, chunk19M072, chunk19M073, chunk19M074, chunk19M075, chunk19M076, chunk19M077, chunk19M078, chunk19M079, chunk19M080, chunk19M081, chunk19M082, chunk19M083, chunk19M084, chunk19M085, chunk19M086, chunk19M087, chunk19M088, chunk19M089, chunk19M090, chunk19M091, chunk19M092, chunk19M093, chunk19M094, chunk19M095, chunk19M096, chunk19M097, chunk19M098, chunk19M099⟩

theorem gly19M_assembled :
    linSumG (tableLeafG table19M) (preLin ((rowsOf19 Me19).take 11) [(1, zero19)]) =
        (193130797130745982191971429817595323554841231360000000000000000000000, 0) ∧
      ∀ p ∈ preLin ((rowsOf19 Me19).take 11) [(1, zero19)], p.2 ∈ table19M.map Prod.fst := by
  decide +kernel

theorem permanent_Me19 :
    (Matrix.of fun (i j : Fin 19) => toCI (Me19 i j)).permanent = (368367761861316646942084178576651236638720000000000000000000000 : ℂ) := by
  have h := glyG_rowsOf19 Me19
  rw [glyG_assemble (rowsOf19 Me19) 11 rest19M rowsOf19_Me_drop table19M table19M_spec _
    gly19M_assembled.1 gly19M_assembled.2] at h
  have h2 : toCI ((193130797130745982191971429817595323554841231360000000000000000000000 : Int), (0 : Int)) = (2 : ℂ) ^ 19 * (368367761861316646942084178576651236638720000000000000000000000 : ℂ) := by
    simp only [toCI]; push_cast; norm_num
  rw [h2] at h
  exact (mul_left_cancel₀ (pow_ne_zero 19 two_ne_zero) h).symm

/-- **Theorem (stricter reading).** -/
theorem positiveOverlapAnomalousBunching : PositiveOverlapAnomalousBunching := by
  obtain ⟨h1, h2⟩ := nineteen_of_permanents permanent_Ae19 permanent_Me19
  obtain ⟨f0, f1, f2⟩ := g19_fibers
  refine ⟨U19, κ19, chi19, g19, U19_spec.1, by decide, chi19_unit, chi19_values.1, chi19_values.2.1,
    chi19_values.2.2, ?_, _, _, h1, h2, by norm_num⟩
  intro s; fin_cases s
  · simp [f0]
  · simp [f1]
  · simp [f2]

end BosonBunching
