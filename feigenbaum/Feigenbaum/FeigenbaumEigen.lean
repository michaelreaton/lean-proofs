import Feigenbaum.FeigenbaumCheck
import Feigenbaum.FeigenbaumDeriv

/-!
# Validating an eigenpair of the derivative

`exists_eigenpair`: if `L` is within `η` of an operator `L0`, and `(δh, vh)` is an approximate
eigenpair of `L0` with an approximate inverse `B` of the linearised eigen-equation, then `L`
has a true eigenpair nearby.  The eigen-equation `L v = δ v` with one coordinate of `v` frozen
is exactly quadratic in the unknown, so the contraction estimate is elementary.

`eigen_of_cert`: the same from finitely many rational checks, for `L = Lfun f` with `f` in the
ball around the data.  `eigen_of_cert_strong` is the same result with the eigenvector exposed:
it is `ev vL + zcL j y` with `‖y‖ ≤ b0 * ρ`, so it keeps coordinate `j` of the data and lies
within `2 * b0 * ρ` of it.
-/

namespace Feigenbaum

open Metric Set

/-! ### Removing one coordinate -/

/-- `y ↦ y - y_j • e_j`. -/
noncomputable def zcL (j : ℕ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (coefL j).smulRight (e j)

theorem zcL_apply (j : ℕ) (y : X) : zcL j y = y - y j • e j := rfl

theorem norm_zcL_le (j : ℕ) (y : X) : ‖zcL j y‖ ≤ 2 * ‖y‖ := by
  rw [zcL_apply]
  have h1 := _root_.norm_sub_le y (y j • e j)
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs] at h1
  have h2 := abs_apply_le y j
  linarith

theorem zcL_apply_self (j : ℕ) (y : X) : (zcL j y) j = 0 := by
  rw [zcL_apply]
  have h : (y - y j • e j) j = y j - (y j • e j) j := rfl
  rw [h, smul_apply, e_apply_self, mul_one, sub_self]

/-! ### The abstract eigenpair theorem -/

theorem exists_eigenpair (L L0 B : X →L[ℝ] X) (vh : X) (δh : ℝ) (j : ℕ) {η b0 κ0 Y V ρ : ℝ}
    (hη : ∀ d, ‖L d - L0 d‖ ≤ η * ‖d‖) (hη0 : 0 ≤ η)
    (hB : ∀ u, ‖B u‖ ≤ b0 * ‖u‖) (hb0 : 0 ≤ b0)
    (hκ : ∀ u, ‖u - (L0 (zcL j (B u)) - δh • zcL j (B u) - (B u) j • vh)‖ ≤ κ0 * ‖u‖)
    (hκ0 : 0 ≤ κ0) (hY : ‖L0 vh - δh • vh‖ ≤ Y) (hV : ‖vh‖ ≤ V) (hρ : 0 ≤ ρ)
    (hκ1 : κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ < 1)
    (hball : Y + η * V + (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ρ ≤ ρ) :
    ∃ y : X, ‖y‖ ≤ b0 * ρ ∧ L (vh + zcL j y) = (δh + y j) • (vh + zcL j y) := by
  have hK0 : 0 ≤ κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ := by positivity
  obtain ⟨Gf, hG⟩ : ∃ Gf : X → X,
      ∀ y, Gf y = L (vh + zcL j y) - (δh + y j) • (vh + zcL j y) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : X → X, ∀ u, Ψ u = u - Gf (B u) := ⟨_, fun _ => rfl⟩
  have hlip : ∀ u1 u2 : X, ‖u1‖ ≤ ρ → ‖u2‖ ≤ ρ →
      ‖Ψ u1 - Ψ u2‖ ≤ (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ‖u1 - u2‖ := by
    intro u1 u2 h1 h2
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 = B u1 := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, y2 = B u2 := ⟨_, rfl⟩
    have hBh : B (u1 - u2) = y1 - y2 := by rw [map_sub, hy1, hy2]
    have hcoef : (y1 - y2) j = y1 j - y2 j := rfl
    have t1 := hκ (u1 - u2)
    rw [hBh] at t1
    have e1 : Ψ u1 - Ψ u2
        = ((u1 - u2) - (L0 (zcL j (y1 - y2)) - δh • zcL j (y1 - y2) - (y1 - y2) j • vh))
          - (L (zcL j (y1 - y2)) - L0 (zcL j (y1 - y2)))
          + (y1 j • zcL j (y1 - y2) + (y1 - y2) j • zcL j y2) := by
      rw [hΨ, hΨ, hG, hG, ← hy1, ← hy2, hcoef]
      simp only [map_sub, map_add]
      module
    rw [e1]
    have t2 := hη (zcL j (y1 - y2))
    have t3 := norm_zcL_le j (y1 - y2)
    have t4 : ‖y1 - y2‖ ≤ b0 * ‖u1 - u2‖ := by rw [← hBh]; exact hB _
    have t5 : ‖y1‖ ≤ b0 * ρ := by
      rw [hy1]; exact (hB u1).trans (mul_le_mul_of_nonneg_left h1 hb0)
    have t6 : ‖y2‖ ≤ b0 * ρ := by
      rw [hy2]; exact (hB u2).trans (mul_le_mul_of_nonneg_left h2 hb0)
    have hD : 0 ≤ ‖u1 - u2‖ := norm_nonneg _
    have t3' : ‖zcL j (y1 - y2)‖ ≤ 2 * (b0 * ‖u1 - u2‖) := t3.trans (by linarith)
    have t7 : ‖y1 j • zcL j (y1 - y2)‖ ≤ (b0 * ρ) * (2 * (b0 * ‖u1 - u2‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_apply_le y1 j).trans t5) t3' (norm_nonneg _) (by positivity)
    have t8 : ‖(y1 - y2) j • zcL j y2‖ ≤ (b0 * ‖u1 - u2‖) * (2 * (b0 * ρ)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_apply_le _ j).trans t4) ((norm_zcL_le j y2).trans (by linarith))
        (norm_nonneg _) (by positivity)
    have t9 : ‖L (zcL j (y1 - y2)) - L0 (zcL j (y1 - y2))‖ ≤ η * (2 * (b0 * ‖u1 - u2‖)) :=
      t2.trans (mul_le_mul_of_nonneg_left t3' hη0)
    have s1 := norm_add_le
      (((u1 - u2) - (L0 (zcL j (y1 - y2)) - δh • zcL j (y1 - y2) - (y1 - y2) j • vh))
        - (L (zcL j (y1 - y2)) - L0 (zcL j (y1 - y2))))
      (y1 j • zcL j (y1 - y2) + (y1 - y2) j • zcL j y2)
    have s2 := _root_.norm_sub_le
      ((u1 - u2) - (L0 (zcL j (y1 - y2)) - δh • zcL j (y1 - y2) - (y1 - y2) j • vh))
      (L (zcL j (y1 - y2)) - L0 (zcL j (y1 - y2)))
    have s3 := norm_add_le (y1 j • zcL j (y1 - y2)) ((y1 - y2) j • zcL j y2)
    have fin : ‖((u1 - u2) - (L0 (zcL j (y1 - y2)) - δh • zcL j (y1 - y2) - (y1 - y2) j • vh))
          - (L (zcL j (y1 - y2)) - L0 (zcL j (y1 - y2)))
          + (y1 j • zcL j (y1 - y2) + (y1 - y2) j • zcL j y2)‖
        ≤ κ0 * ‖u1 - u2‖ + η * (2 * (b0 * ‖u1 - u2‖))
          + ((b0 * ρ) * (2 * (b0 * ‖u1 - u2‖)) + (b0 * ‖u1 - u2‖) * (2 * (b0 * ρ))) := by
      linarith
    exact fin.trans (le_of_eq (by ring))
  have hΨ0 : ‖Ψ 0‖ ≤ Y + η * V := by
    have e0 : (0 : X) j = 0 := rfl
    rw [hΨ, hG, map_zero, map_zero, e0, add_zero, add_zero, zero_sub, norm_neg]
    have e1 : L vh - δh • vh = (L0 vh - δh • vh) + (L vh - L0 vh) := by abel
    rw [e1]
    have h1 := norm_add_le (L0 vh - δh • vh) (L vh - L0 vh)
    have h2 := hη vh
    have h3 : η * ‖vh‖ ≤ η * V := mul_le_mul_of_nonneg_left hV hη0
    linarith
  have hmaps : MapsTo Ψ (closedBall (0 : X) ρ) (closedBall (0 : X) ρ) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    have h1 := hlip u 0 hu (by simpa using hρ)
    rw [sub_zero] at h1
    have h2 := norm_le_insert' (Ψ u) (Ψ 0)
    have h3 : (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ‖u‖
        ≤ (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ρ := mul_le_mul_of_nonneg_left hu hK0
    linarith
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ :=
    ⟨⟨_, hK0⟩, rfl⟩
  have hcontr : ContractingWith K (hmaps.restrict Ψ _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · have : (K : ℝ) < ((1 : NNReal) : ℝ) := by rw [hK]; simpa using hκ1
      exact_mod_cast this
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hK]
      exact hlip x y (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2)
  obtain ⟨u, hu, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (x := 0) (mem_closedBall_self hρ) (edist_ne_top _ _)
  have h1 : Ψ u = u := hfix
  rw [hΨ, hG] at h1
  refine ⟨B u, (hB u).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hb0), ?_⟩
  exact sub_eq_zero.mp (sub_eq_self.mp h1)

/-! ### The approximate inverse, with a scalar on the tail -/

/-- `B u = τ • u + ∑_{j < n} u_j • (col_j - τ • e_j)`. -/
noncomputable def BL (τ : ℝ) (cols : List (List ℚ)) : X →L[ℝ] X :=
  τ • ContinuousLinearMap.id ℝ X
    + ∑ j ∈ Finset.range cols.length, (coefL j).smulRight (ev (cols.getD j []) - τ • e j)

theorem BL_apply (τ : ℝ) (cols : List (List ℚ)) (u : X) :
    BL τ cols u
      = τ • u + ∑ j ∈ Finset.range cols.length, u j • (ev (cols.getD j []) - τ • e j) := by
  simp [BL, coefL_apply]

theorem BL_e_lt (τ : ℝ) {cols : List (List ℚ)} {k : ℕ} (h : k < cols.length) :
    BL τ cols (e k) = ev (cols.getD k []) := by
  rw [BL_apply, Finset.sum_eq_single k]
  · rw [e_apply_self, one_smul]; abel
  · intro j _ hj; rw [e_apply_ne hj, zero_smul]
  · intro hk; exact absurd (Finset.mem_range.mpr h) hk

theorem BL_e_ge (τ : ℝ) {cols : List (List ℚ)} {k : ℕ} (h : cols.length ≤ k) :
    BL τ cols (e k) = τ • e k := by
  rw [BL_apply, Finset.sum_eq_zero, add_zero]
  intro j hj
  have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
  rw [e_apply_ne hjk, zero_smul]

theorem norm_BL_le (τ : ℝ) (cols : List (List ℚ)) (b0 : ℚ) (h1 : |τ| ≤ b0)
    (hc : ∀ i < cols.length, norm1 (cols.getD i []) ≤ b0) (u : X) :
    ‖BL τ cols u‖ ≤ (b0 : ℝ) * ‖u‖ := by
  refine opNorm_le_of_basis (BL τ cols) b0 (fun k => ?_) u
  by_cases hk : k < cols.length
  · rw [BL_e_lt τ hk]
    exact (norm_ev_le _).trans (castLe (hc k hk))
  · rw [BL_e_ge τ (not_lt.mp hk), norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact h1

/-! ### Columns of the linearised eigen-equation -/

/-- Coefficient list of `zcL j (ev c)`. -/
def zcList (j : ℕ) (c : List ℚ) : List ℚ := padd c (psmul (-(c.getD j 0)) (unitL j))

theorem ev_zcList (j : ℕ) (c : List ℚ) : ev (zcList j c) = zcL j (ev c) := by
  unfold zcList
  rw [ev_padd, ev_psmul, ev_unitL, zcL_apply, ev_apply]
  push_cast
  module

/-- Ball for the `k`-th column of `1 - D B`. -/
def colBallE (LE : List Ball) (vL : List ℚ) (δh : ℚ) (j k : ℕ) (c : List ℚ) : Ball :=
  bAdd (bConst (unitL k)) (bSmul (-1)
    (bAdd (bAdd (bComb (zcList j c) LE) (bConst (psmul (-δh) (zcList j c))))
      (bConst (psmul (-(c.getD j 0)) vL))))

theorem norm_colE_le (M : X →L[ℝ] X) (LE : List Ball) (hLE : AllMem (fun i => M (e i)) 0 LE)
    (vL : List ℚ) (δh : ℚ) (j k : ℕ) (c : List ℚ) (hlen : (zcList j c).length ≤ LE.length) :
    ‖e k - (M (zcL j (ev c)) - (δh : ℝ) • zcL j (ev c) - (ev c) j • ev vL)‖
      ≤ ((bNorm (colBallE LE vL δh j k c) : ℚ) : ℝ) := by
  have h1 : Mem (bComb (zcList j c) LE) (M (ev (zcList j c))) := by
    have h := mem_bComb M (zcList j c) LE 0 hlen hLE
    rwa [evFrom_eq, pow_zero, one_mul] at h
  have h2 := mem_bAdd (mem_bConst (unitL k)) (mem_bSmul (-1)
    (mem_bAdd (mem_bAdd h1 (mem_bConst (psmul (-δh) (zcList j c))))
      (mem_bConst (psmul (-(c.getD j 0)) vL))))
  rw [ev_unitL, ev_psmul, ev_psmul, ev_zcList] at h2
  have e1 : e k - (M (zcL j (ev c)) - (δh : ℝ) • zcL j (ev c) - (ev c) j • ev vL)
      = e k + ((-1 : ℚ) : ℝ) • (M (zcL j (ev c)) + ((-δh : ℚ) : ℝ) • zcL j (ev c)
        + ((-(c.getD j 0) : ℚ) : ℝ) • ev vL) := by
    rw [ev_apply]
    push_cast
    module
  rw [e1]
  exact h2.norm_le

/-! ### Eigenpair from a certificate -/

/-- Finitely many rational checks give an eigenpair of `Lfun f` for every `f` in the ball; the
eigenvector is `ev vL + zcL j y` and the eigenvalue `δh + y j`, with `‖y‖ ≤ b0 * ρ`. -/
theorem eigen_of_cert_strong (fbL : List ℚ) (LE : List Ball) (qn Un R r : ℚ) {f : X}
    (hH : Hyp (ev fbL) (R : ℝ)) (hLE : AllMem (fun i => Lfun (ev fbL) (e i)) 0 LE)
    (hqn : ‖qOf (ev fbL)‖ ≤ (qn : ℝ)) (hqn1 : qn ≤ 1) (hqq : qn + 244 / 5 * r ≤ 694 / 1000)
    (hUn : ‖dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL))‖ ≤ (Un : ℝ))
    (hf : ‖f - ev fbL‖ ≤ (r : ℝ)) (hr0 : 0 ≤ r) (hrR : r < R)
    (vL : List ℚ) (δh : ℚ) (j : ℕ) (bcols : List (List ℚ)) (b0 κ0 Y ρ η : ℚ)
    (hδ : 0 < δh) (hj : j < bcols.length)
    (hvlen : vL.length ≤ LE.length) (hη : 2 * 10 ^ 6 * R ≤ η)
    (hY : bNorm (bAdd (bComb vL LE) (bConst (psmul (-δh) vL))) ≤ Y)
    (hcols : ∀ i < bcols.length, (zcList j (bcols.getD i [])).length ≤ LE.length
      ∧ bNorm (colBallE LE vL δh j i (bcols.getD i [])) ≤ κ0)
    (htail : 1 / δh * (1 / lbQ fbL * (qn ^ bcols.length + Un * (1 / 2) ^ bcols.length)) ≤ κ0)
    (hκ0 : 0 ≤ κ0) (hb1 : 1 / δh ≤ b0) (hb : ∀ i < bcols.length, norm1 (bcols.getD i []) ≤ b0)
    (hρ : 0 ≤ ρ) (hκ1 : κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ < 1)
    (hball : Y + η * norm1 vL + (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ρ ≤ ρ) :
    ∃ y : X, ‖y‖ ≤ (b0 : ℝ) * ρ
      ∧ Lfun f (ev vL + zcL j y) = ((δh : ℝ) + y j) • (ev vL + zcL j y) := by
  have hr0' : (0 : ℝ) ≤ r := by have h := castLe hr0; push_cast at h; exact h
  have hrR' : (r : ℝ) < R := castLt hrR
  have hfR : ‖f - ev fbL‖ ≤ (R : ℝ) := hf.trans hrR'.le
  have hδ' : (0 : ℝ) < δh := by have h := castLt hδ; push_cast at h; exact h
  have hqq' : ‖qOf (ev fbL)‖ + 244 / 5 * (r : ℝ) ≤ 694 / 1000 := by
    have h := castLe hqq; push_cast at h; linarith
  have hsb : ‖sig (lam (ev fbL))‖ ≤ 1 := (hH.norm_sig hH.self_mem).trans (by norm_num)
  have hqb : ‖qOf (ev fbL)‖ ≤ 1 := (hH.norm_qOf hH.self_mem).trans (by norm_num)
  have hsf : ‖sig (lam f)‖ ≤ 1 := (hH.norm_sig hfR).trans (by norm_num)
  have hqf : ‖qOf f‖ ≤ 1 := (hH.norm_qOf hfR).trans (by norm_num)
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
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = -(1 / (δh : ℝ)) := ⟨_, rfl⟩
  have hτabs : |τ| = 1 / (δh : ℝ) := by
    rw [hτ, abs_neg, abs_of_pos (by positivity)]
  have hb1' : (1 / (δh : ℝ)) ≤ b0 := by have h := castLe hb1; push_cast at h; exact h
  have hb0 : (0 : ℝ) ≤ b0 := le_trans (by positivity) hb1'
  have hBn := norm_BL_le τ bcols b0 (by rw [hτabs]; exact hb1') hb
  have hqn1' : (qn : ℝ) ≤ 1 := by have h := castLe hqn1; push_cast at h; exact h
  have hn : 1 ≤ bcols.length := by omega
  have ht' : 1 / (δh : ℝ) * (1 / (lbQ fbL : ℝ) * ((qn : ℝ) ^ bcols.length
      + (Un : ℝ) * (1 / 2) ^ bcols.length)) ≤ κ0 := by
    have h := castLe htail; push_cast at h; exact h
  obtain ⟨M, hM⟩ : ∃ M : X →L[ℝ] X, ∀ u, M u = u - (LL (ev fbL) hsb hqb (zcL j (BL τ bcols u))
      - (δh : ℝ) • zcL j (BL τ bcols u) - (BL τ bcols u) j • ev vL) :=
    ⟨ContinuousLinearMap.id ℝ X - ((LL (ev fbL) hsb hqb).comp ((zcL j).comp (BL τ bcols))
      - (δh : ℝ) • ((zcL j).comp (BL τ bcols))
      - ((coefL j).comp (BL τ bcols)).smulRight (ev vL)), fun u => rfl⟩
  have hκ : ∀ u : X, ‖u - (LL (ev fbL) hsb hqb (zcL j (BL τ bcols u))
      - (δh : ℝ) • zcL j (BL τ bcols u) - (BL τ bcols u) j • ev vL)‖ ≤ (κ0 : ℝ) * ‖u‖ := by
    intro u
    rw [← hM]
    refine opNorm_le_of_basis M κ0 (fun k => ?_) u
    rw [hM]
    by_cases hk : k < bcols.length
    · rw [BL_e_lt τ hk]
      obtain ⟨hlen, hbk⟩ := hcols k hk
      exact (norm_colE_le _ LE hLE' vL δh j k _ hlen).trans (castLe hbk)
    · have hk' := not_lt.mp hk
      have hjk : j ≠ k := by omega
      have e0 : (τ • e k) j = 0 := by rw [smul_apply, e_apply_ne hjk, mul_zero]
      have e1 : zcL j (τ • e k) = τ • e k := by rw [zcL_apply, e0, zero_smul, sub_zero]
      rw [BL_e_ge τ hk', e1, e0, zero_smul, sub_zero, map_smul, hLLb]
      have e2 : e k - (τ • Lfun (ev fbL) (e k) - (δh : ℝ) • τ • e k)
          = (-τ) • Lfun (ev fbL) (e k) := by
        have e3 : (δh : ℝ) * τ = -1 := by rw [hτ]; field_simp
        rw [smul_smul, e3]
        module
      rw [e2, norm_smul, norm_neg, Real.norm_eq_abs, hτabs]
      have h1 := norm_Lfun_tail hH hqn hqn1' hUn hn hk'
      rw [lam_ev, ← one_div] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ht'
  have hYn : ‖LL (ev fbL) hsb hqb (ev vL) - (δh : ℝ) • ev vL‖ ≤ (Y : ℝ) := by
    have h1 : Mem (bComb vL LE) (LL (ev fbL) hsb hqb (ev vL)) := by
      have h := mem_bComb (LL (ev fbL) hsb hqb) vL LE 0 hvlen hLE'
      rwa [evFrom_eq, pow_zero, one_mul] at h
    have h2 := mem_bAdd h1 (mem_bConst (psmul (-δh) vL))
    rw [ev_psmul] at h2
    have e1 : LL (ev fbL) hsb hqb (ev vL) - (δh : ℝ) • ev vL
        = LL (ev fbL) hsb hqb (ev vL) + ((-δh : ℚ) : ℝ) • ev vL := by
      push_cast; module
    rw [e1]
    exact h2.norm_le.trans (castLe hY)
  have hκ0' : (0 : ℝ) ≤ κ0 := by have h := castLe hκ0; push_cast at h; exact h
  have hρ' : (0 : ℝ) ≤ ρ := by have h := castLe hρ; push_cast at h; exact h
  have hκ1' : (κ0 : ℝ) + 2 * η * b0 + 4 * (b0 : ℝ) ^ 2 * ρ < 1 := by
    have h := castLt hκ1; push_cast at h; exact h
  have hball' : (Y : ℝ) + η * (norm1 vL : ℝ)
      + (κ0 + 2 * η * b0 + 4 * (b0 : ℝ) ^ 2 * ρ) * ρ ≤ ρ := by
    have h := castLe hball; push_cast at h; exact h
  obtain ⟨y, hy, heq⟩ := exists_eigenpair (LL f hsf hqf) (LL (ev fbL) hsb hqb) (BL τ bcols)
    (ev vL) (δh : ℝ) j hpert hη0 hBn hb0 hκ hκ0' hYn (norm_ev_le vL) hρ' hκ1' hball'
  exact ⟨y, hy, by rw [← hLLf]; exact heq⟩

/-- Finitely many rational checks give an eigenpair of `Lfun f` for every `f` in the ball. -/
theorem eigen_of_cert (fbL : List ℚ) (LE : List Ball) (qn Un R r : ℚ) {f : X}
    (hH : Hyp (ev fbL) (R : ℝ)) (hLE : AllMem (fun i => Lfun (ev fbL) (e i)) 0 LE)
    (hqn : ‖qOf (ev fbL)‖ ≤ (qn : ℝ)) (hqn1 : qn ≤ 1) (hqq : qn + 244 / 5 * r ≤ 694 / 1000)
    (hUn : ‖dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL))‖ ≤ (Un : ℝ))
    (hf : ‖f - ev fbL‖ ≤ (r : ℝ)) (hr0 : 0 ≤ r) (hrR : r < R)
    (vL : List ℚ) (δh : ℚ) (j : ℕ) (bcols : List (List ℚ)) (b0 κ0 Y ρ η : ℚ)
    (hδ : 0 < δh) (hj : j < bcols.length) (hvj : vL.getD j 0 ≠ 0)
    (hvlen : vL.length ≤ LE.length) (hη : 2 * 10 ^ 6 * R ≤ η)
    (hY : bNorm (bAdd (bComb vL LE) (bConst (psmul (-δh) vL))) ≤ Y)
    (hcols : ∀ i < bcols.length, (zcList j (bcols.getD i [])).length ≤ LE.length
      ∧ bNorm (colBallE LE vL δh j i (bcols.getD i [])) ≤ κ0)
    (htail : 1 / δh * (1 / lbQ fbL * (qn ^ bcols.length + Un * (1 / 2) ^ bcols.length)) ≤ κ0)
    (hκ0 : 0 ≤ κ0) (hb1 : 1 / δh ≤ b0) (hb : ∀ i < bcols.length, norm1 (bcols.getD i []) ≤ b0)
    (hρ : 0 ≤ ρ) (hκ1 : κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ < 1)
    (hball : Y + η * norm1 vL + (κ0 + 2 * η * b0 + 4 * b0 ^ 2 * ρ) * ρ ≤ ρ) :
    ∃ (v : X) (δ : ℝ), v ≠ 0 ∧ Lfun f v = δ • v ∧ |δ - (δh : ℝ)| ≤ (b0 : ℝ) * ρ := by
  obtain ⟨y, hy, heq⟩ := eigen_of_cert_strong fbL LE qn Un R r hH hLE hqn hqn1 hqq hUn hf hr0 hrR
    vL δh j bcols b0 κ0 Y ρ η hδ hj hvlen hη hY hcols htail hκ0 hb1 hb hρ hκ1 hball
  refine ⟨ev vL + zcL j y, (δh : ℝ) + y j, ?_, heq, ?_⟩
  · intro h0
    have h1 : (ev vL + zcL j y) j = (ev vL) j + (zcL j y) j := rfl
    rw [h0, zcL_apply_self, ev_apply, add_zero] at h1
    have h2 : ((vL.getD j 0 : ℚ) : ℝ) = 0 := h1.symm
    exact hvj (by exact_mod_cast h2)
  · rw [add_sub_cancel_left]
    exact (abs_apply_le y j).trans hy

end Feigenbaum
