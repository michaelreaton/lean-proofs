import Feigenbaum.FeigenbaumHyp
import Feigenbaum.FeigenbaumEigen
import Feigenbaum.FeigenbaumNormalised

/-!
# Soundness of the hyperbolicity certificate

Generic in the data.  `L = LL f` is the derivative of the doubling operator at a point `f` of
the ball around the rational data `fbL`, `v` is a vector within `εv` of the rational vector
`vL`, `EL` is the value at `x = 0` and `psiL j vj = (coordinate j) / vj`.  The deflated operator
is `D = deflOp EL (psiL j vj) 1 v ∘ L`.

`hyp_of_cert`: from rational matrices `scols` (a change of basis `S`, the identity beyond the
first `n` coordinates) and `rcols` (its exact inverse `R`), the kernel-checkable inequalities

* `S R = 1` on the first `n` basis vectors (`hSR`),
* every column of `R D₀ S` has `ℓ¹` norm at most `ρ0` (`hcols`, `htail`), where `D₀` is the
  deflated operator of the data (`ev fbL`, `ev vL`),
* `ρ0 + ‖R‖ ‖D - D₀‖ ‖S‖ ≤ ρ` (`hρ`),

give `‖Dⁿ x‖ ≤ s0 r0 ρⁿ ‖x‖` for all `n`, together with the operator bounds needed by
`hyperbolic_splitting`.
-/

namespace Feigenbaum

/-! ### Lists of enclosures -/

theorem allMem_getD {F : ℕ → X} (bs : List Ball) : ∀ (k i : ℕ), AllMem F k bs → i < bs.length →
    Mem (bs.getD i (bConst [])) (F (k + i)) := by
  induction bs with
  | nil => intro k i _ hi; simp at hi
  | cons b bs ih =>
    intro k i h hi
    have h' : Mem b (F k) ∧ AllMem F (k + 1) bs := h
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      have h2 := ih (k + 1) i h'.2 (by simpa using hi)
      have e : k + 1 + i = k + (i + 1) := by omega
      rw [e] at h2
      simpa using h2

theorem allMem_bConst (M : X →L[ℝ] X) (cols : List (List ℚ)) : ∀ k : ℕ,
    (∀ i < cols.length, M (e (k + i)) = ev (cols.getD i [])) →
    AllMem (fun i => M (e i)) k (cols.map bConst) := by
  induction cols with
  | nil => intro k _; exact trivial
  | cons c cols ih =>
    intro k h
    change Mem (bConst c) (M (e k)) ∧ AllMem (fun i => M (e i)) (k + 1) (cols.map bConst)
    refine ⟨?_, ih (k + 1) fun i hi => ?_⟩
    · have h0 := h 0 (by simp)
      simp only [add_zero, List.getD_cons_zero] at h0
      rw [h0]
      exact mem_bConst c
    · have h1 := h (i + 1) (by simpa using hi)
      have e1 : k + (i + 1) = k + 1 + i := by omega
      rw [e1] at h1
      simpa using h1

/-- The image of a coefficient list under an operator, from enclosures of its columns. -/
theorem mem_bComb_ev (M : X →L[ℝ] X) (c : List ℚ) (bs : List Ball) (hlen : c.length ≤ bs.length)
    (h : AllMem (fun i => M (e i)) 0 bs) : Mem (bComb c bs) (M (ev c)) := by
  have h1 := mem_bComb M c bs 0 hlen h
  rwa [evFrom_eq, pow_zero, one_mul] at h1

/-! ### The deflation -/

/-- The functional `x ↦ x_j / vj`. -/
noncomputable def psiL (j : ℕ) (vj : ℝ) : X →L[ℝ] ℝ := vj⁻¹ • coefL j

theorem psiL_apply (j : ℕ) (vj : ℝ) (x : X) : psiL j vj x = vj⁻¹ * x j := rfl

theorem abs_psiL_le (j : ℕ) (vj : ℝ) (x : X) : |psiL j vj x| ≤ 1 / |vj| * ‖x‖ := by
  rw [psiL_apply, abs_mul, abs_inv, one_div]
  exact mul_le_mul_of_nonneg_left (abs_apply_le x j) (inv_nonneg.mpr (abs_nonneg _))

/-- The deflation on coefficient lists: subtract the value at `x = 0` from the constant
coefficient, then the multiple of `vL` that kills coordinate `j`. -/
def deflL (vL : List ℚ) (j : ℕ) (c : List ℚ) : List ℚ :=
  padd (padd c [-(pevQ c (-2 / 5))])
    (psmul (-((padd c [-(pevQ c (-2 / 5))]).getD j 0 / vL.getD j 0)) vL)

theorem EL_ev (c : List ℚ) : EL (ev c) = ((pevQ c (-2 / 5) : ℚ) : ℝ) := by
  change evl (-2 / 5) (ev c) = _
  rw [evl_ev abs_t0_le]
  have e1 := pev_cast c (-2 / 5)
  push_cast at e1
  exact e1

theorem ev_deflL (vL : List ℚ) (j : ℕ) (c : List ℚ) :
    ev (deflL vL j c)
      = deflOp EL (psiL j ((vL.getD j 0 : ℚ) : ℝ)) 1 (ev vL) (ev c) := by
  have h1 : ev (padd c [-(pevQ c (-2 / 5))]) = ev c - EL (ev c) • (1 : X) := by
    rw [ev_padd, EL_ev]
    simp only [ev, mul_zero, add_zero]
    push_cast
    module
  have h2 : (ev c - EL (ev c) • (1 : X)) j
      = (((padd c [-(pevQ c (-2 / 5))]).getD j 0 : ℚ) : ℝ) := by
    rw [← h1, ev_apply]
  rw [deflOp_apply, psiL_apply, h2, deflL, ev_padd, ev_psmul, h1]
  push_cast
  module

theorem norm_deflOp_le {ψ : X →L[ℝ] ℝ} {Ψ Vn : ℝ} (hΨ : ∀ x, |ψ x| ≤ Ψ * ‖x‖) (hΨ0 : 0 ≤ Ψ)
    {v : X} (hV : ‖v‖ ≤ Vn) (z : X) : ‖deflOp EL ψ 1 v z‖ ≤ 2 * (1 + Ψ * Vn) * ‖z‖ := by
  have hVn0 : 0 ≤ Vn := (norm_nonneg v).trans hV
  rw [deflOp_apply]
  have h0 : ‖z - EL z • (1 : X)‖ ≤ 2 * ‖z‖ := by
    have h := _root_.norm_sub_le z (EL z • (1 : X))
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs] at h
    linarith [abs_EL_le z]
  have h1 := _root_.norm_sub_le (z - EL z • (1 : X)) (ψ (z - EL z • (1 : X)) • v)
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 : |ψ (z - EL z • (1 : X))| * ‖v‖ ≤ Ψ * ‖z - EL z • (1 : X)‖ * Vn :=
    mul_le_mul (hΨ _) hV (norm_nonneg _) (by positivity)
  have h3 : (1 + Ψ * Vn) * ‖z - EL z • (1 : X)‖ ≤ (1 + Ψ * Vn) * (2 * ‖z‖) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  linarith

/-- The deflated operators of two nearby triples (operator, eigenvector) are close. -/
theorem norm_defl_sub_le (L L0 : X →L[ℝ] X) (ψ : X →L[ℝ] ℝ) {Ψ Vn η Λ0 εv : ℝ} {v v0 : X}
    (hη : ∀ d, ‖L d - L0 d‖ ≤ η * ‖d‖) (hΛ0 : ∀ d, ‖L0 d‖ ≤ Λ0 * ‖d‖)
    (hΨ : ∀ x, |ψ x| ≤ Ψ * ‖x‖) (hΨ0 : 0 ≤ Ψ) (hV : ‖v‖ ≤ Vn) (hv : ‖v - v0‖ ≤ εv) (x : X) :
    ‖deflOp EL ψ 1 v (L x) - deflOp EL ψ 1 v0 (L0 x)‖
      ≤ (2 * (1 + Ψ * Vn) * η + 2 * Ψ * εv * Λ0) * ‖x‖ := by
  have hVn0 : 0 ≤ Vn := (norm_nonneg v).trans hV
  have hε0 : 0 ≤ εv := (norm_nonneg _).trans hv
  have e : deflOp EL ψ 1 v (L x) - deflOp EL ψ 1 v0 (L0 x)
      = deflOp EL ψ 1 v (L x - L0 x)
        - ψ (L0 x - EL (L0 x) • (1 : X)) • (v - v0) := by
    simp only [deflOp_apply, map_sub, map_smul]
    module
  rw [e]
  have t1 : ‖deflOp EL ψ 1 v (L x - L0 x)‖ ≤ 2 * (1 + Ψ * Vn) * (η * ‖x‖) :=
    (norm_deflOp_le hΨ hΨ0 hV _).trans (mul_le_mul_of_nonneg_left (hη x) (by positivity))
  have h0 : ‖L0 x - EL (L0 x) • (1 : X)‖ ≤ 2 * (Λ0 * ‖x‖) := by
    have h := _root_.norm_sub_le (L0 x) (EL (L0 x) • (1 : X))
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs] at h
    linarith [abs_EL_le (L0 x), hΛ0 x]
  have t2 : ‖ψ (L0 x - EL (L0 x) • (1 : X)) • (v - v0)‖ ≤ Ψ * (2 * (Λ0 * ‖x‖)) * εv := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hΨ _).trans (mul_le_mul_of_nonneg_left h0 hΨ0)) hv (norm_nonneg _)
      (mul_nonneg hΨ0 ((norm_nonneg _).trans h0))
  have t3 := _root_.norm_sub_le (deflOp EL ψ 1 v (L x - L0 x))
    (ψ (L0 x - EL (L0 x) • (1 : X)) • (v - v0))
  linarith

/-! ### From the certificate to the decay of the deflated operator -/

/-- Finitely many rational checks give exponential decay of the powers of the deflated
derivative, at every point `f` of the ball and for every `v` close to the data `vL`. -/
theorem hyp_of_cert (fbL : List ℚ) (LE : List Ball) (qn Un R r : ℚ) {f : X}
    (hH : Hyp (ev fbL) (R : ℝ)) (hLE : AllMem (fun i => Lfun (ev fbL) (e i)) 0 LE)
    (hqn : ‖qOf (ev fbL)‖ ≤ (qn : ℝ)) (hqn1 : qn ≤ 1) (hqq : qn + 244 / 5 * r ≤ 694 / 1000)
    (hUn : ‖dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL))‖ ≤ (Un : ℝ))
    (hf : ‖f - ev fbL‖ ≤ (r : ℝ)) (hr0 : 0 ≤ r) (hrR : r < R)
    (vL : List ℚ) (j : ℕ) (scols rcols : List (List ℚ)) (η εv Ψ p0 Λ0 r0 s0 ρ0 ρ : ℚ)
    {v : X} (hv : ‖v - ev vL‖ ≤ (εv : ℝ)) (hη : 2 * 10 ^ 6 * R ≤ η)
    (hΨ : 1 / |vL.getD j 0| ≤ Ψ) (hΨ0 : 0 ≤ Ψ) (hp0 : 2 * (1 + Ψ * (norm1 vL + εv)) ≤ p0)
    (hlenS : scols.length = LE.length) (hlenR : rcols.length = LE.length) (hn : 1 ≤ LE.length)
    (hSR : ∀ k < rcols.length, (rcols.getD k []).length ≤ scols.length
      ∧ bNorm (bAdd (bComb (rcols.getD k []) (scols.map bConst))
          (bConst (psmul (-1) (unitL k)))) ≤ 0)
    (hr1 : 1 ≤ r0) (hrc : ∀ i < rcols.length, norm1 (rcols.getD i []) ≤ r0)
    (hs1 : 1 ≤ s0) (hsc : ∀ i < scols.length, norm1 (scols.getD i []) ≤ s0)
    (hΛ : ∀ i < LE.length, bNorm (LE.getD i (bConst [])) ≤ Λ0)
    (htailΛ : 1 / lbQ fbL * (qn ^ LE.length + Un * (1 / 2) ^ LE.length) ≤ Λ0)
    (hcols : ∀ k < scols.length, (scols.getD k []).length ≤ LE.length
      ∧ (deflL vL j (bComb (scols.getD k []) LE).1).length ≤ rcols.length
      ∧ bNorm (bComb (deflL vL j (bComb (scols.getD k []) LE).1) (rcols.map bConst))
          + r0 * (p0 * (bComb (scols.getD k []) LE).2) ≤ ρ0)
    (htail : r0 * (p0 * (1 / lbQ fbL * (qn ^ LE.length + Un * (1 / 2) ^ LE.length))) ≤ ρ0)
    (hρ : ρ0 + r0 * ((p0 * η + 2 * Ψ * εv * Λ0) * s0) ≤ ρ)
    (hsf : ‖sig (lam f)‖ ≤ 1) (hqf : ‖qOf f‖ ≤ 1) :
    (∀ (n : ℕ) (x : X),
      ‖(((deflOp EL (psiL j ((vL.getD j 0 : ℚ) : ℝ)) 1 v).comp (LL f hsf hqf)) ^ n) x‖
        ≤ (s0 : ℝ) * r0 * (ρ : ℝ) ^ n * ‖x‖)
    ∧ (∀ x, |psiL j ((vL.getD j 0 : ℚ) : ℝ) x| ≤ (Ψ : ℝ) * ‖x‖)
    ∧ (∀ x, ‖LL f hsf hqf x‖ ≤ ((Λ0 : ℝ) + η) * ‖x‖)
    ∧ ‖v‖ ≤ ((norm1 vL : ℚ) : ℝ) + εv := by
  have hr0' : (0 : ℝ) ≤ r := by have h := castLe hr0; push_cast at h; exact h
  have hrR' : (r : ℝ) < R := castLt hrR
  have hqq' : ‖qOf (ev fbL)‖ + 244 / 5 * (r : ℝ) ≤ 694 / 1000 := by
    have h := castLe hqq; push_cast at h; linarith
  have hsb : ‖sig (lam (ev fbL))‖ ≤ 1 := (hH.norm_sig hH.self_mem).trans (by norm_num)
  have hqb : ‖qOf (ev fbL)‖ ≤ 1 := (hH.norm_qOf hH.self_mem).trans (by norm_num)
  have hLLb : ∀ d, LL (ev fbL) hsb hqb d = Lfun (ev fbL) d := LL_apply _ hsb hqb
  have hLLf : ∀ d, LL f hsf hqf d = Lfun f d := LL_apply _ hsf hqf
  have hLE' : AllMem (fun i => LL (ev fbL) hsb hqb (e i)) 0 LE := by
    have e1 : (fun i => LL (ev fbL) hsb hqb (e i)) = fun i => Lfun (ev fbL) (e i) :=
      funext fun i => hLLb _
    rw [e1]; exact hLE
  have hη' : (2 * 10 ^ 6 * (R : ℝ)) ≤ η := by have h := castLe hη; push_cast at h; exact h
  have hη0 : (0 : ℝ) ≤ η := le_trans (by have := hH.r0; positivity) hη'
  have hpert : ∀ d, ‖LL f hsf hqf d - LL (ev fbL) hsb hqb d‖ ≤ (η : ℝ) * ‖d‖ := by
    intro d
    rw [hLLf, hLLb]
    exact (Lfun_perturb hH hf hr0' hrR' hqq' d).trans
      (mul_le_mul_of_nonneg_right hη' (norm_nonneg _))
  -- the scalar constants
  have hΨ' : (1 : ℝ) / |((vL.getD j 0 : ℚ) : ℝ)| ≤ Ψ := by
    have h := castLe hΨ; push_cast at h; exact h
  have hΨ0' : (0 : ℝ) ≤ Ψ := by have h := castLe hΨ0; push_cast at h; exact h
  have hε0 : (0 : ℝ) ≤ εv := (norm_nonneg _).trans hv
  have hp0' : 2 * (1 + (Ψ : ℝ) * (((norm1 vL : ℚ) : ℝ) + εv)) ≤ p0 := by
    have h := castLe hp0; push_cast at h; exact h
  have hV0 : ‖ev vL‖ ≤ ((norm1 vL : ℚ) : ℝ) + εv := by
    have := norm_ev_le vL; linarith
  have hVn : ‖v‖ ≤ ((norm1 vL : ℚ) : ℝ) + εv := by
    have h1 := norm_le_insert' v (ev vL)
    have h2 := norm_ev_le vL
    linarith
  have hp00 : (0 : ℝ) ≤ p0 := le_trans (by have := (norm_nonneg v).trans hVn; positivity) hp0'
  have hr1' : (1 : ℝ) ≤ r0 := by have h := castLe hr1; push_cast at h; exact h
  have hs1' : (1 : ℝ) ≤ s0 := by have h := castLe hs1; push_cast at h; exact h
  have hqn1' : (qn : ℝ) ≤ 1 := by have h := castLe hqn1; push_cast at h; exact h
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : X →L[ℝ] ℝ, ψ = psiL j ((vL.getD j 0 : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hψdef]
  have hψb : ∀ x, |ψ x| ≤ (Ψ : ℝ) * ‖x‖ := by
    intro x
    rw [hψdef]
    exact (abs_psiL_le j _ x).trans (mul_le_mul_of_nonneg_right hΨ' (norm_nonneg _))
  have hdefl : ∀ (w z : X), ‖w‖ ≤ ((norm1 vL : ℚ) : ℝ) + εv →
      ‖deflOp EL ψ 1 w z‖ ≤ (p0 : ℝ) * ‖z‖ := by
    intro w z hw
    exact (norm_deflOp_le hψb hΨ0' hw z).trans (mul_le_mul_of_nonneg_right hp0' (norm_nonneg _))
  -- the tail of the derivative at the data
  have hlamb : lam (ev fbL) = ((lbQ fbL : ℚ) : ℝ) := lam_ev fbL
  have htl : ∀ k, LE.length ≤ k → ‖LL (ev fbL) hsb hqb (e k)‖
      ≤ 1 / (lbQ fbL : ℝ) * ((qn : ℝ) ^ LE.length + (Un : ℝ) * (1 / 2) ^ LE.length) := by
    intro k hk
    rw [hLLb]
    have h1 := norm_Lfun_tail hH hqn hqn1' hUn hn hk
    rwa [hlamb, ← one_div] at h1
  have htailΛ' : 1 / (lbQ fbL : ℝ) * ((qn : ℝ) ^ LE.length + (Un : ℝ) * (1 / 2) ^ LE.length)
      ≤ Λ0 := by
    have h := castLe htailΛ; push_cast at h; exact h
  have hL0 : ∀ d, ‖LL (ev fbL) hsb hqb d‖ ≤ (Λ0 : ℝ) * ‖d‖ := by
    intro d
    refine opNorm_le_of_basis _ Λ0 (fun k => ?_) d
    by_cases hk : k < LE.length
    · have h1 := allMem_getD LE 0 k hLE' hk
      rw [zero_add] at h1
      exact h1.norm_le.trans (castLe (hΛ k hk))
    · exact (htl k (not_lt.mp hk)).trans htailΛ'
  have hΛ00 : (0 : ℝ) ≤ Λ0 := by
    have h := hL0 (e 0)
    rw [norm_e, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLf : ∀ x, ‖LL f hsf hqf x‖ ≤ ((Λ0 : ℝ) + η) * ‖x‖ := by
    intro x
    have h1 := norm_le_insert' (LL f hsf hqf x) (LL (ev fbL) hsb hqb x)
    have h2 := hpert x
    have h3 := hL0 x
    linarith
  refine ⟨?_, hψb, hLf, hVn⟩
  -- the change of basis
  obtain ⟨S, hSdef⟩ : ∃ S : X →L[ℝ] X, S = BL 1 scols := ⟨_, rfl⟩
  obtain ⟨Rm, hRdef⟩ : ∃ Rm : X →L[ℝ] X, Rm = BL 1 rcols := ⟨_, rfl⟩
  have hS_lt : ∀ k, k < scols.length → S (e k) = ev (scols.getD k []) := by
    intro k hk; rw [hSdef]; exact BL_e_lt 1 hk
  have hS_ge : ∀ k, scols.length ≤ k → S (e k) = e k := by
    intro k hk; rw [hSdef, BL_e_ge 1 hk, one_smul]
  have hR_lt : ∀ k, k < rcols.length → Rm (e k) = ev (rcols.getD k []) := by
    intro k hk; rw [hRdef]; exact BL_e_lt 1 hk
  have hR_ge : ∀ k, rcols.length ≤ k → Rm (e k) = e k := by
    intro k hk; rw [hRdef, BL_e_ge 1 hk, one_smul]
  have hSn : ∀ x, ‖S x‖ ≤ (s0 : ℝ) * ‖x‖ := by
    intro x; rw [hSdef]
    exact norm_BL_le 1 scols s0 (by rw [abs_one]; exact hs1') hsc x
  have hRn : ∀ x, ‖Rm x‖ ≤ (r0 : ℝ) * ‖x‖ := by
    intro x; rw [hRdef]
    exact norm_BL_le 1 rcols r0 (by rw [abs_one]; exact hr1') hrc x
  have hSb : AllMem (fun i => S (e i)) 0 (scols.map bConst) :=
    allMem_bConst S scols 0 fun i hi => by rw [zero_add]; exact hS_lt i hi
  have hRb : AllMem (fun i => Rm (e i)) 0 (rcols.map bConst) :=
    allMem_bConst Rm rcols 0 fun i hi => by rw [zero_add]; exact hR_lt i hi
  have hSR : ∀ x, S (Rm x) = x := by
    intro x
    have hz : ‖(S.comp Rm - ContinuousLinearMap.id ℝ X) x‖ ≤ 0 * ‖x‖ := by
      refine opNorm_le_of_basis _ 0 (fun k => ?_) x
      change ‖S (Rm (e k)) - e k‖ ≤ 0
      by_cases hk : k < rcols.length
      · obtain ⟨hlen, hb⟩ := hSR k hk
        rw [hR_lt k hk]
        have h1 := mem_bComb_ev S (rcols.getD k []) (scols.map bConst)
          (by rw [List.length_map]; exact hlen) hSb
        have h2 := h1.sub_norm_le (unitL k)
        rw [ev_unitL] at h2
        have h3 := castLe hb
        push_cast at h3
        exact h2.trans h3
      · have hk' := not_lt.mp hk
        rw [hR_ge k hk', hS_ge k (by omega), sub_self, norm_zero]
    rw [zero_mul] at hz
    have h0 := norm_le_zero_iff.mp hz
    exact sub_eq_zero.mp h0
  -- the deflated operators
  obtain ⟨D, hDdef⟩ : ∃ D : X →L[ℝ] X, D = (deflOp EL ψ 1 v).comp (LL f hsf hqf) := ⟨_, rfl⟩
  obtain ⟨D0, hD0def⟩ : ∃ D0 : X →L[ℝ] X,
      D0 = (deflOp EL ψ 1 (ev vL)).comp (LL (ev fbL) hsb hqb) := ⟨_, rfl⟩
  rw [← hDdef]
  have hDx : ∀ x, D x = deflOp EL ψ 1 v (LL f hsf hqf x) := by intro x; rw [hDdef]; rfl
  have hD0x : ∀ x, D0 x = deflOp EL ψ 1 (ev vL) (LL (ev fbL) hsb hqb x) := by
    intro x; rw [hD0def]; rfl
  obtain ⟨εD, hεD⟩ : ∃ εD : ℝ, εD = (p0 : ℝ) * η + 2 * Ψ * εv * Λ0 := ⟨_, rfl⟩
  have hεD0 : 0 ≤ εD := by rw [hεD]; positivity
  have hDD0 : ∀ x, ‖D x - D0 x‖ ≤ εD * ‖x‖ := by
    intro x
    rw [hDx, hD0x]
    refine (norm_defl_sub_le _ _ ψ hpert hL0 hψb hΨ0' hVn hv x).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hεD]
    have : 2 * (1 + (Ψ : ℝ) * (((norm1 vL : ℚ) : ℝ) + εv)) * η ≤ (p0 : ℝ) * η :=
      mul_le_mul_of_nonneg_right hp0' hη0
    linarith
  have htail' : (r0 : ℝ) * ((p0 : ℝ) * (1 / (lbQ fbL : ℝ) * ((qn : ℝ) ^ LE.length
      + (Un : ℝ) * (1 / 2) ^ LE.length))) ≤ ρ0 := by
    have h := castLe htail; push_cast at h; exact h
  have hr00 : (0 : ℝ) ≤ r0 := by linarith
  have hcol : ∀ k, ‖Rm (D0 (S (e k)))‖ ≤ (ρ0 : ℝ) := by
    intro k
    by_cases hk : k < scols.length
    · obtain ⟨hlen1, hlen2, hb⟩ := hcols k hk
      obtain ⟨c, hc⟩ : ∃ c, c = scols.getD k [] := ⟨_, rfl⟩
      rw [← hc] at hlen1 hlen2 hb
      rw [hS_lt k hk, ← hc, hD0x]
      have hB := mem_bComb_ev (LL (ev fbL) hsb hqb) c LE hlen1 hLE'
      obtain ⟨z, hz⟩ : ∃ z, z = LL (ev fbL) hsb hqb (ev c) := ⟨_, rfl⟩
      rw [← hz] at hB ⊢
      obtain ⟨B, hBdef⟩ : ∃ B : Ball, B = bComb c LE := ⟨_, rfl⟩
      rw [← hBdef] at hB hlen2 hb
      have hBm : ‖z - ev B.1‖ ≤ ((B.2 : ℚ) : ℝ) := hB
      have e1 : deflOp EL ψ 1 (ev vL) z
          = ev (deflL vL j B.1) + deflOp EL ψ 1 (ev vL) (z - ev B.1) := by
        rw [ev_deflL, ← hψdef, ← map_add]
        congr 1; abel
      rw [e1, map_add]
      have t1 : ‖Rm (ev (deflL vL j B.1))‖
          ≤ ((bNorm (bComb (deflL vL j B.1) (rcols.map bConst)) : ℚ) : ℝ) :=
        (mem_bComb_ev Rm _ (rcols.map bConst) (by rw [List.length_map]; exact hlen2) hRb).norm_le
      have t2 : ‖Rm (deflOp EL ψ 1 (ev vL) (z - ev B.1))‖
          ≤ (r0 : ℝ) * ((p0 : ℝ) * ((B.2 : ℚ) : ℝ)) :=
        (hRn _).trans (mul_le_mul_of_nonneg_left
          ((hdefl _ _ hV0).trans (mul_le_mul_of_nonneg_left hBm hp00)) hr00)
      have h3 := castLe hb
      push_cast at h3
      exact (norm_add_le _ _).trans (by linarith)
    · have hk' := not_lt.mp hk
      have hkL : LE.length ≤ k := by omega
      rw [hS_ge k hk', hD0x]
      refine ((hRn _).trans (mul_le_mul_of_nonneg_left
        ((hdefl _ _ hV0).trans (mul_le_mul_of_nonneg_left (htl k hkL) hp00)) hr00)).trans htail'
  have hρ0' : (0 : ℝ) ≤ ρ0 := (norm_nonneg _).trans (hcol 0)
  have hρ' : (ρ0 : ℝ) + r0 * (εD * s0) ≤ ρ := by
    have h := castLe hρ; push_cast at h; rw [hεD]; exact h
  have hs00 : (0 : ℝ) ≤ s0 := by linarith
  have hρ00 : (0 : ℝ) ≤ ρ := by
    have : 0 ≤ (r0 : ℝ) * (εD * s0) := by positivity
    linarith
  have hall : ∀ y, ‖Rm (D (S y))‖ ≤ (ρ : ℝ) * ‖y‖ := by
    intro y
    have hA : ‖(Rm.comp (D0.comp S)) y‖ ≤ (ρ0 : ℝ) * ‖y‖ :=
      opNorm_le_of_basis _ ρ0 (fun k => hcol k) y
    have hA' : ‖Rm (D0 (S y))‖ ≤ (ρ0 : ℝ) * ‖y‖ := hA
    have e2 : Rm (D (S y)) = Rm (D0 (S y)) + Rm (D (S y) - D0 (S y)) := by
      rw [← map_add]; congr 1; abel
    rw [e2]
    have t2 : ‖Rm (D (S y) - D0 (S y))‖ ≤ (r0 : ℝ) * (εD * ((s0 : ℝ) * ‖y‖)) :=
      (hRn _).trans (mul_le_mul_of_nonneg_left
        ((hDD0 _).trans (mul_le_mul_of_nonneg_left (hSn y) hεD0)) hr00)
    have t3 : ((ρ0 : ℝ) + r0 * (εD * s0)) * ‖y‖ ≤ (ρ : ℝ) * ‖y‖ :=
      mul_le_mul_of_nonneg_right hρ' (norm_nonneg _)
    have t4 := norm_add_le (Rm (D0 (S y))) (Rm (D (S y) - D0 (S y)))
    nlinarith
  exact fun n x => pow_bound_of_conj D Rm S hSR hall hρ00 hRn hSn hs00 n x

end Feigenbaum
