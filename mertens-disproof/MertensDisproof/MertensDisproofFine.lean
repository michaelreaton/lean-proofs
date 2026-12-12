module

public import MertensDisproof.MertensDisproofCover
public import MertensDisproof.MertensDisproofMoebius

@[expose] public section

/-!
# One zero of zeta to high accuracy, and its term in the exponential sum

`fineChk` computes the enclosure of zeta on a tiny disc centred on the critical line, shows that
the disc contains exactly one zero `1/2 + iγ`, which lies on the line, and bounds from below the
term `2 tri(γ) Re(res(γ) e^{iγy})` of the sum in Ingham's method.
-/

namespace MertensDisproof

open Complex Metric Set

theorem int_div_err (x : ℤ) {K : ℕ} (hK : 0 < K) :
    |(x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Int.emod_add_mul_ediv x K
  have h2 := Int.emod_nonneg x (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos x (by exact_mod_cast hK : (0 : ℤ) < K)
  have h1' : (x : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) + K * ((x / (K : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((x % (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % (K : ℤ) : ℤ) : ℝ) < K := by exact_mod_cast h3
  have e : (x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) / K := by
    field_simp; linarith
  rw [e, abs_of_nonneg (by positivity), div_le_one hKr]
  exact h3'.le

theorem abs_mul_le_div {δ c L : ℝ} (hδ : |δ| ≤ 1 / L) : |c * δ| ≤ |c| / L := by
  rw [abs_mul]
  calc |c| * |δ| ≤ |c| * (1 / L) := mul_le_mul_of_nonneg_left hδ (abs_nonneg c)
    _ = |c| / L := by ring

/-! ### A certified reciprocal -/

/-- The ball `u ± err` for `1 / W`, where `x` is a ball for `W`, checked by multiplying. -/
def binv (D : ℕ) (x : Ball) (u : GI) : Option Ball :=
  if (bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0))) < D then
    some (u, n1 u * ((bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0)))) /
      (D - ((bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0))))) + 1)
  else none

theorem binv_sound {D : ℕ} (hD : 0 < D) {x y : Ball} {u : GI} {W : ℂ} (hx : Rp D x W)
    (h : binv D x u = some y) : W ≠ 0 ∧ Rp D y (1 / W) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hu : Rp D (u, 0) (gz u / (D : ℂ)) := by
    unfold Rp Ap
    have : (D : ℂ) * (gz u / (D : ℂ)) = gz u := by field_simp
    simp [this]
  have hP := hx.mul hD hu
  unfold binv at h
  generalize bmul D x (u, 0) = P at hP h
  split_ifs at h with hε
  have hy := Option.some.inj h
  unfold Rp Ap at hP
  have e1 : (D : ℂ) * (W * (gz u / (D : ℂ))) = W * gz u := by field_simp
  rw [e1] at hP
  generalize hεd : P.2 + n1 (gadd P.1 (gneg ((D : ℤ), 0))) = ε at hε hy
  have hθ : ‖W * gz u - (D : ℂ)‖ ≤ (ε : ℝ) := by
    have k := norm_gz_le (gadd P.1 (gneg ((D : ℤ), 0)))
    rw [gz_gadd, gz_gneg] at k
    have e2 : gz ((D : ℤ), 0) = (D : ℂ) := by simp [gz]
    rw [e2] at k
    have e3 : W * gz u - (D : ℂ) = (W * gz u - gz P.1) + (gz P.1 + -(D : ℂ)) := by ring
    rw [e3, ← hεd]; push_cast
    exact (norm_add_le _ _).trans (add_le_add hP k)
  have hεr : (ε : ℝ) < D := by exact_mod_cast hε
  have hlow : (D : ℝ) - ε ≤ ‖W‖ * ‖gz u‖ := by
    rw [← norm_mul]
    have k := norm_add_le ((D : ℂ) - W * gz u) (W * gz u)
    rw [sub_add_cancel, Complex.norm_natCast, norm_sub_rev] at k
    linarith
  have hW : W ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hlow
    linarith
  refine ⟨hW, ?_⟩
  have hWpos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  rw [← hy]
  unfold Rp Ap
  dsimp only
  have e4 : (D : ℂ) * (1 / W) - gz u = ((D : ℂ) - W * gz u) / W := by field_simp
  rw [e4, norm_div, div_le_iff₀ hWpos, norm_sub_rev]
  refine hθ.trans ?_
  have hDε : 0 < D - ε := by omega
  have q := real_div_le_nat_div_succ (n1 u * ε) hDε
  generalize n1 u * ε / (D - ε) = B at q ⊢
  have hc : ((D - ε : ℕ) : ℝ) = (D : ℝ) - ε := by rw [Nat.cast_sub hε.le]
  rw [hc, div_le_iff₀ (by linarith)] at q
  push_cast at q ⊢
  have t1 : (D : ℝ) - ε ≤ ‖W‖ * (n1 u : ℝ) :=
    hlow.trans (mul_le_mul_of_nonneg_left (norm_gz_le u) hWpos.le)
  have t2 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg ε : (0 : ℝ) ≤ ε)
  have t3 := mul_le_mul_of_nonneg_left q hWpos.le
  have t4 : (ε : ℝ) * ((D : ℝ) - ε) ≤ ((B : ℝ) + 1) * ‖W‖ * ((D : ℝ) - ε) := by linarith
  exact le_of_mul_le_mul_right t4 (by linarith)

/-! ### The exponential of an imaginary number

Squaring a ball with the general product loses a factor up to `2√2` per step; for a number of
modulus one the loss is exactly `2`. -/

/-- The square of a ball for a number of modulus one. -/
def bmulU (D : ℕ) (x : Ball) : Ball := (gdiv (gmul x.1 x.1) D, x.2 * (2 * D + x.2) / D + 3)

theorem bmulU_sound {D : ℕ} (hD : 0 < D) {x : Ball} {w : ℂ} (hx : Rp D x w) (hw : ‖w‖ = 1) :
    Rp D (bmulU D x) (w * w) := by
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold Rp at *
  have hn : ‖(D : ℂ) * w‖ = (D : ℝ) := by rw [norm_mul, hw, mul_one, Complex.norm_natCast]
  have h1 : ‖(D : ℂ) * w - gz x.1‖ ≤ (x.2 : ℝ) := hx
  have h2 : ‖(D : ℂ) * w + gz x.1‖ ≤ 2 * (D : ℝ) + x.2 := by
    have e : (D : ℂ) * w + gz x.1 = 2 * ((D : ℂ) * w) - ((D : ℂ) * w - gz x.1) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn]
    norm_num
    linarith
  have hA : Ap (gmul x.1 x.1) (x.2 * (2 * D + x.2)) ((D : ℂ) * w * ((D : ℂ) * w)) := by
    unfold Ap
    rw [gz_gmul]
    have e : (D : ℂ) * w * ((D : ℂ) * w) - gz x.1 * gz x.1 =
        ((D : ℂ) * w - gz x.1) * ((D : ℂ) * w + gz x.1) := by ring
    rw [e, norm_mul]
    push_cast
    exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have e : (D : ℂ) * (w * w) = (D : ℂ) * w * ((D : ℂ) * w) / (D : ℂ) := by field_simp
  rw [e]
  exact hA.div hD

def bsqU (D : ℕ) : ℕ → Ball → Ball
  | 0, b => b
  | m + 1, b => bsqU D m (bmulU D b)

theorem bsqU_sound {D : ℕ} (hD : 0 < D) :
    ∀ (m : ℕ) (b : Ball) (w : ℂ), Rp D b w → ‖w‖ = 1 → Rp D (bsqU D m b) (w ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero => intro b w h _; simpa [bsqU] using h
  | succ m ih =>
    intro b w h hw
    have := ih _ _ (bmulU_sound hD h hw) (by rw [norm_mul, hw, mul_one])
    rw [← pow_two, ← pow_mul, ← pow_succ'] at this
    exact this

/-- `exp` of an imaginary number: scale down by `2 ^ m`, Taylor, square `m` times. -/
def bexpI (D K m : ℕ) (x : Ball) : Option Ball :=
  match bexp D K 0 (bdivN x (2 ^ m)) with
  | none => none
  | some y => some (bsqU D m y)

theorem bexpI_sound {D K m : ℕ} (hD : 0 < D) (hK : 0 < K) {x y : Ball} {t : ℝ}
    (hx : Rp D x (I * (t : ℂ))) (h : bexpI D K m x = some y) : Rp D y (cexp (I * (t : ℂ))) := by
  unfold bexpI at h
  cases h0 : bexp D K 0 (bdivN x (2 ^ m)) with
  | none => rw [h0] at h; exact absurd h (by simp)
  | some y0 =>
    rw [h0] at h
    have hy := Option.some.inj h
    have h2m : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    have h1 := bexp_sound hD hK (hx.divN h2m) h0
    have e1 : I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ) = ((t / (2 ^ m : ℕ) : ℝ) : ℂ) * I := by
      push_cast; ring
    have hn : ‖cexp (I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ))‖ = 1 := by
      rw [e1]; exact Complex.norm_exp_ofReal_mul_I _
    have h2 := bsqU_sound hD m y0 _ h1 hn
    rw [← Complex.exp_nat_mul] at h2
    have e2 : ((2 ^ m : ℕ) : ℂ) * (I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ)) = I * (t : ℂ) := by
      have : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2m.ne'
      field_simp
    rw [e2] at h2
    rw [← hy]
    exact h2

/-! ### Locating the zero -/

theorem fine_zero {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (hE : Encl D R Tn Td cs E)
    (hR : 2 ≤ R) {κ : ℕ} (hκ : 2 * E + (maj3 1 2 cs).2.2 / 2 + 1 ≤ κ)
    (h1 : κ + (bev2 0 1 cs).2.2 < nlow (bev2 0 1 cs).2.1)
    (h2 : 2 * (n1 (bev2 0 1 cs).1.1 + (bev2 0 1 cs).1.2 + E) ≤
      nlow (bev2 0 1 cs).2.1 - (bev2 0 1 cs).2.2 - κ) :
    ∃ x : ℝ, |x| * ((nlow (bev2 0 1 cs).2.1 - (bev2 0 1 cs).2.2 - κ : ℕ) : ℝ) ≤
          ((n1 (bev2 0 1 cs).1.1 + (bev2 0 1 cs).1.2 + E : ℕ) : ℝ) ∧
        riemannZeta (sv (cellS0 Tn Td) R (x : ℂ)) = 0 ∧
        Ap (bev2 0 1 cs).2.1 ((bev2 0 1 cs).2.2 + κ)
          ((D : ℂ) * (deriv riemannZeta (sv (cellS0 Tn Td) R (x : ℂ)) * (I / (R : ℂ)))) := by
  obtain ⟨s1, s2⟩ := bev2_sound 0 (Md := 1) one_pos cs
  have z0 : ((0 : ℤ) : ℂ) / ((1 : ℕ) : ℂ) = 0 := by simp
  rw [z0] at s1 s2
  rw [pev3_fst] at s1
  generalize bev2 0 1 cs = bv at *
  have s1' : ‖gpev cs 0 - gz bv.1.1‖ ≤ (bv.1.2 : ℝ) := s1
  have s2' : ‖pd1 cs 0 - gz bv.2.1‖ ≤ (bv.2.2 : ℝ) := s2
  have hT := hE.tm
  have hf := hE.diff
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.hD.ne'
  have hκr : 2 * (E : ℝ) + ((maj3 1 2 cs).2.2 : ℝ) / 2 ≤ (κ : ℝ) := by
    have q := real_div_le_nat_div_succ (maj3 1 2 cs).2.2 (by norm_num : 0 < 2)
    have : ((2 * E + (maj3 1 2 cs).2.2 / 2 + 1 : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    push_cast at this q
    linarith
  have hd : ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
      ‖deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - pd1 cs 0‖ ≤ (κ : ℝ) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    have h := deriv_approx hf hT (a := 1) (b := 2) (by norm_num) (g := 0) (v := v)
      (by simp) (by simpa using hv)
    rw [sub_zero] at h
    have hB : (0 : ℝ) ≤ ((maj3 1 2 cs).2.2 : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hv hB
    have e : (E : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 2 * E := by
      push_cast; ring
    rw [e] at h
    linarith
  have hcl : (nlow bv.2.1 : ℝ) - (bv.2.2 : ℝ) ≤ ‖pd1 cs 0‖ := by
    have k1 := nlow_le bv.2.1
    have k2 : ‖gz bv.2.1‖ ≤ ‖pd1 cs 0‖ + ‖pd1 cs 0 - gz bv.2.1‖ := by
      have := norm_sub_le (pd1 cs 0) (pd1 cs 0 - gz bv.2.1)
      rwa [sub_sub_cancel] at this
    linarith
  have h1r : (κ : ℝ) + (bv.2.2 : ℝ) < (nlow bv.2.1 : ℝ) := by exact_mod_cast h1
  have hκc : (κ : ℝ) < ‖pd1 cs 0‖ := by linarith
  have hxd : ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) = (nlow bv.2.1 : ℝ) - bv.2.2 - κ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hf0 : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤ ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) := by
    have a1 : ‖(D : ℂ) * cellF Tn Td R 0 - gpev cs 0‖ ≤ (E : ℝ) := hT 0 (by simp)
    have a2 : ‖gpev cs 0‖ ≤ ((n1 bv.1.1 + bv.1.2 : ℕ) : ℝ) := Ap.norm_le s1
    have a3 : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤
        ‖(D : ℂ) * cellF Tn Td R 0 - gpev cs 0‖ + ‖gpev cs 0‖ := by
      have := norm_add_le ((D : ℂ) * cellF Tn Td R 0 - gpev cs 0) (gpev cs 0)
      rwa [sub_add_cancel] at this
    push_cast at a2 ⊢
    linarith
  have h2r : 2 * ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) ≤ ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h0 : ‖(fun w => (D : ℂ) * cellF Tn Td R w) 0‖ ≤ (‖pd1 cs 0‖ - (κ : ℝ)) * (1 / 2) := by
    rw [hxd] at h2r
    have : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤ (‖pd1 cs 0‖ - (κ : ℝ)) * (1 / 2) := by linarith
    exact this
  have hfd : ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
      DifferentiableAt ℂ (fun w => (D : ℂ) * cellF Tn Td R w) v := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    exact hf v (by linarith)
  obtain ⟨v, hv, hfv, hvb⟩ := exists_zero_of_deriv_approx (by norm_num) hfd hd hκc h0
  have hinj : InjOn (fun w => riemannZeta (sv (cellS0 Tn Td) R w))
      (closedBall (0 : ℂ) (1 / 2)) := by
    have hi := injOn_of_deriv_approx hfd hd hκc
    intro a ha b hb hab
    refine hi ha hb ?_
    have hab' : riemannZeta (sv (cellS0 Tn Td) R a) = riemannZeta (sv (cellS0 Tn Td) R b) := hab
    show (D : ℂ) * cellF Tn Td R a = (D : ℂ) * cellF Tn Td R b
    unfold cellF
    rw [hab']
  have hz : riemannZeta (sv (cellS0 Tn Td) R v) = 0 := by
    have : (D : ℂ) * riemannZeta (sv (cellS0 Tn Td) R v) = 0 := hfv
    exact (mul_eq_zero.mp this).resolve_left hDc
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have him : v.im = 0 := im_eq_zero_of_injOn hE.hR (g := 0) (by simp) (η := 1 / 2)
    (by rw [norm_zero]; linarith) hinj hv hz
  have hvx : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hv1 : ‖v‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right] at hv; linarith
  have hn : ‖v‖ = |v.re| := by
    conv_lhs => rw [hvx]
    rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨v.re, ?_, ?_, ?_⟩
  · rw [hxd, ← hn]
    have t := mul_le_mul_of_nonneg_left
      (show (nlow bv.2.1 : ℝ) - bv.2.2 - κ ≤ ‖pd1 cs 0‖ - κ by linarith) (norm_nonneg v)
    have hvb' : ‖v‖ * (‖pd1 cs 0‖ - (κ : ℝ)) ≤ ‖(D : ℂ) * cellF Tn Td R 0‖ := hvb
    linarith
  · rw [← hvx]; exact hz
  · rw [← hvx]
    have hder := (hE.hasDerivAt hv1).deriv
    have hdv := hd v hv
    unfold Ap
    rw [← hder]
    have e : deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - gz bv.2.1 =
        (deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - pd1 cs 0) + (pd1 cs 0 - gz bv.2.1) := by
      ring
    rw [e]
    push_cast
    exact (norm_add_le _ _).trans (by linarith)

/-! ### The check -/

/-- Global parameters of the fine cells. -/
structure FG where
  D : ℕ
  R : ℕ
  d : ℕ
  N : ℕ
  M : ℕ
  K : ℕ
  ms : ℕ
  fuel : ℕ
  Td : ℕ
  Dl : ℕ
  Yn : ℤ
  Yd : ℕ
  TTn : ℕ
  TTd : ℕ
  Ke : ℕ
  me : ℕ
  logs : List (ℕ × ℤ × ℕ)
  bs : List (ℤ × ℕ)
  bbn : ℕ
  bbd : ℕ

/-- Parameters of one fine cell. -/
structure FP where
  Tn : ℕ
  q : List GI
  u : GI
  lo : ℤ

def kap (E B2 : ℕ) : ℕ := 2 * E + B2 / 2 + 1

def rhoBall (g : FG) (p : FP) : Ball := (scOf g.D p.Tn g.Td, 2 + (g.D / g.Dl + 1))

def thetaBall (g : FG) (p : FP) : Ball :=
  ((0, ((g.D * p.Tn : ℕ) : ℤ) * g.Yn / ((g.Td * g.Yd : ℕ) : ℤ)),
    1 + (g.D * g.Yn.natAbs / (g.Dl * g.Yd) + 1))

def triBall (g : FG) (p : FP) : Ball :=
  (((g.D : ℤ) - ((g.D * p.Tn * g.TTd / (g.Td * g.TTn) : ℕ) : ℤ), 0),
    1 + (g.D * g.TTd / (g.Dl * g.TTn) + 1))

def fineTail (lo : ℤ) (b : Ball) : Bool := decide (lo ≤ 2 * (b.1.1 - (b.2 : ℤ)))

def fineStep (g : FG) (p : FP) (E B2 : ℕ) (bv : (GI × ℕ) × (GI × ℕ)) : Bool :=
  decide (2 ≤ g.R ∧ 0 < g.Td ∧ 0 < g.Dl ∧ 0 < g.Yd ∧ 0 < g.TTn ∧ 0 < g.TTd ∧ 0 < g.Ke ∧
      kap E B2 + bv.2.2 < nlow bv.2.1 ∧
      2 * (n1 bv.1.1 + bv.1.2 + E) ≤ nlow bv.2.1 - bv.2.2 - kap E B2 ∧
      (n1 bv.1.1 + bv.1.2 + E) * g.Dl ≤ (nlow bv.2.1 - bv.2.2 - kap E B2) * g.R ∧
      g.Td < p.Tn * g.Dl ∧ (p.Tn * g.Dl + g.Td) * g.TTd < g.TTn * g.Td * g.Dl) &&
    (match binv g.D (bmul g.D (rhoBall g p)
        (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + kap E B2))) p.u with
    | none => false
    | some U =>
      match bexpI g.D g.Ke g.me (thetaBall g p) with
      | none => false
      | some Ex => fineTail p.lo (bmul g.D (bmul g.D U Ex) (triBall g p)))

def fineChk (g : FG) (p : FP) : Bool :=
  match zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => false
  | some r => fineStep g p r.2 (maj3 1 2 r.1).2.2 (bev2 0 1 r.1)

/-- What a fine cell certifies about its zero `γ`. -/
def FineOK (g : FG) (p : FP) (γ : ℝ) : Prop :=
  |γ - (p.Tn : ℝ) / g.Td| ≤ 1 / (g.Dl : ℝ) ∧ 0 < γ ∧ γ < (g.TTn : ℝ) / g.TTd ∧
    riemannZeta (rho γ) = 0 ∧ deriv riemannZeta (rho γ) ≠ 0 ∧
    (p.lo : ℝ) ≤ (g.D : ℝ) *
      (2 * (tri ((g.TTn : ℝ) / g.TTd) γ * (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re))

theorem fineStep_sound {g : FG} {p : FP} {cs : List GI} {E : ℕ}
    (hE : Encl g.D g.R p.Tn g.Td cs E)
    (h : fineStep g p E (maj3 1 2 cs).2.2 (bev2 0 1 cs) = true) : ∃ γ : ℝ, FineOK g p γ := by
  unfold fineStep at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hm⟩ := h
  obtain ⟨hR, hTd, hDl, hYd, hTTn, hTTd, hKe, h1, h2, h3, h4, h5⟩ := of_decide_eq_true hc
  obtain ⟨x, hx, hz, hA⟩ := fine_zero hE hR (κ := kap E (maj3 1 2 cs).2.2) (le_refl _) h1 h2
  generalize kap E (maj3 1 2 cs).2.2 = κ at *
  generalize bev2 0 1 cs = bv at *
  have hD := hE.hD
  have hR0 := hE.hR
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hDc : (g.D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hRr : (0 : ℝ) < g.R := by exact_mod_cast hR0
  have hRc : (g.R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR0.ne'
  have hTdr : (0 : ℝ) < g.Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < g.Dl := by exact_mod_cast hDl
  have hYdr : (0 : ℝ) < g.Yd := by exact_mod_cast hYd
  have hTTnr : (0 : ℝ) < g.TTn := by exact_mod_cast hTTn
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hxdpos : 0 < nlow bv.2.1 - bv.2.2 - κ := by omega
  have hδb : |x / (g.R : ℝ)| ≤ 1 / (g.Dl : ℝ) := by
    have h3r : ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) * g.Dl ≤
        ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) * g.R := by exact_mod_cast h3
    have hxdr : (0 : ℝ) < ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by exact_mod_cast hxdpos
    rw [abs_div, abs_of_pos hRr, div_le_div_iff₀ hRr hDlr, one_mul]
    have a := mul_le_mul_of_nonneg_right hx hDlr.le
    have : |x| * g.Dl * ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) ≤
        g.R * ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hxdr
  generalize hδ : x / (g.R : ℝ) = δ at hδb
  have hxδ : x = δ * g.R := by rw [← hδ, div_mul_cancel₀ _ hRr.ne']
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδb
  have hγpos : 0 < (p.Tn : ℝ) / g.Td + δ := by
    have a : (g.Td : ℝ) < p.Tn * g.Dl := by exact_mod_cast h4
    have : 1 / (g.Dl : ℝ) < (p.Tn : ℝ) / g.Td := by
      rw [div_lt_div_iff₀ hDlr hTdr]; linarith
    linarith
  have hγT : (p.Tn : ℝ) / g.Td + δ < (g.TTn : ℝ) / g.TTd := by
    have h5r : ((p.Tn : ℝ) * g.Dl + g.Td) * g.TTd < g.TTn * g.Td * g.Dl := by exact_mod_cast h5
    have : (p.Tn : ℝ) / g.Td + 1 / g.Dl < (g.TTn : ℝ) / g.TTd := by
      rw [div_add_div _ _ hTdr.ne' hDlr.ne', div_lt_div_iff₀ (by positivity) hTTdr]
      linarith
    linarith
  generalize hγ : (p.Tn : ℝ) / g.Td + δ = γ at hγpos hγT
  have hrho : rho γ = sv (cellS0 p.Tn g.Td) g.R (x : ℂ) := by
    have e : (γ - (p.Tn : ℝ) / g.Td) * g.R = x := by
      rw [← hγ, add_sub_cancel_left, hxδ]
    rw [rho_eq_sv p.Tn g.Td hR0 γ, e]
  have hrho2 : rho γ = cellS0 p.Tn g.Td + I * (δ : ℂ) := by
    unfold rho cellS0; rw [← hγ]; push_cast; ring
  rw [← hrho] at hz hA
  -- the ball for `ρ`
  have b1 : Rp g.D (rhoBall g p) (rho γ) := by
    unfold Rp Ap rhoBall
    dsimp only
    have s := scOf_sound g.D p.Tn hTd
    unfold Ap at s
    push_cast at s
    rw [hrho2, mul_add]
    have e : (g.D : ℂ) * cellS0 p.Tn g.Td + (g.D : ℂ) * (I * (δ : ℂ)) -
        gz (scOf g.D p.Tn g.Td) =
        ((g.D : ℂ) * cellS0 p.Tn g.Td - gz (scOf g.D p.Tn g.Td)) +
          (g.D : ℂ) * (I * (δ : ℂ)) := by ring
    rw [e]
    have n2 : ‖(g.D : ℂ) * (I * (δ : ℂ))‖ ≤ (g.D : ℝ) / g.Dl := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      calc (g.D : ℝ) * |δ| ≤ g.D * (1 / g.Dl) := mul_le_mul_of_nonneg_left hδb hDr.le
        _ = _ := by ring
    have q := real_div_le_nat_div_succ g.D hDl
    push_cast
    exact (norm_add_le _ _).trans (by linarith)
  -- the ball for `ζ'(ρ)`
  have b2 : Rp g.D (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + κ))
      (deriv riemannZeta (rho γ)) := by
    have t := (hA.smulZ (g.R : ℤ)).rot
    rw [Int.natAbs_natCast, Int.cast_natCast] at t
    have e : (g.D : ℂ) * deriv riemannZeta (rho γ) =
        -I * ((g.R : ℂ) * ((g.D : ℂ) * (deriv riemannZeta (rho γ) * (I / (g.R : ℂ))))) := by
      generalize deriv riemannZeta (rho γ) = Z
      have hRR : (g.R : ℂ) / (g.R : ℂ) = 1 := div_self hRc
      rw [show -I * ((g.R : ℂ) * ((g.D : ℂ) * (Z * (I / (g.R : ℂ))))) =
        (g.D : ℂ) * Z * (-(I * I)) * ((g.R : ℂ) / (g.R : ℂ)) by ring, hRR, Complex.I_mul_I]
      ring
    unfold Rp
    rw [e]
    exact t
  have bW := b1.mul hD b2
  cases hU : binv g.D (bmul g.D (rhoBall g p)
      (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + κ))) p.u with
  | none => rw [hU] at hm; exact absurd hm (by simp)
  | some U =>
    rw [hU] at hm
    cases hEx : bexpI g.D g.Ke g.me (thetaBall g p) with
    | none => rw [hEx] at hm; exact absurd hm (by simp)
    | some Ex =>
      rw [hEx] at hm
      have hlo : p.lo ≤ 2 * ((bmul g.D (bmul g.D U Ex) (triBall g p)).1.1 -
          ((bmul g.D (bmul g.D U Ex) (triBall g p)).2 : ℤ)) := of_decide_eq_true hm
      obtain ⟨hW0, bU⟩ := binv_sound hD bW hU
      -- the ball for `i γ y`
      have bθ : Rp g.D (thetaBall g p) (I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ)) := by
        unfold Rp Ap thetaBall
        dsimp only
        have hK : 0 < g.Td * g.Yd := Nat.mul_pos hTd hYd
        have i1 := int_div_err (((g.D * p.Tn : ℕ) : ℤ) * g.Yn) hK
        generalize ((g.D * p.Tn : ℕ) : ℤ) * g.Yn / ((g.Td * g.Yd : ℕ) : ℤ) = C at i1 ⊢
        have q := real_div_le_nat_div_succ (g.D * g.Yn.natAbs) (Nat.mul_pos hDl hYd)
        generalize g.D * g.Yn.natAbs / (g.Dl * g.Yd) = C2 at q ⊢
        have e : (g.D : ℂ) * (I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ)) - gz ((0, C) : GI) =
            I * (((g.D : ℝ) * γ * ((g.Yn : ℝ) / g.Yd) - C : ℝ) : ℂ) := by
          simp only [gz]; push_cast; ring
        rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have e2 : (g.D : ℝ) * γ * ((g.Yn : ℝ) / g.Yd) - C =
            (((((g.D * p.Tn : ℕ) : ℤ) * g.Yn : ℤ) : ℝ) / ((g.Td * g.Yd : ℕ) : ℝ) - C) +
              (g.D : ℝ) * ((g.Yn : ℝ) / g.Yd) * δ := by
          rw [← hγ]; push_cast; ring
        have n3 := abs_mul_le_div (c := (g.D : ℝ) * ((g.Yn : ℝ) / g.Yd)) hδb
        have e3 : |(g.D : ℝ) * ((g.Yn : ℝ) / g.Yd)| / g.Dl =
            ((g.D * g.Yn.natAbs : ℕ) : ℝ) / ((g.Dl * g.Yd : ℕ) : ℝ) := by
          have hY : |(g.Yn : ℝ)| = (g.Yn.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [abs_mul, abs_div, abs_of_pos hDr, abs_of_pos hYdr, hY]
          push_cast; field_simp
        rw [e3] at n3
        rw [e2]
        have t := abs_add_le
          (((((g.D * p.Tn : ℕ) : ℤ) * g.Yn : ℤ) : ℝ) / ((g.Td * g.Yd : ℕ) : ℝ) - C)
          ((g.D : ℝ) * ((g.Yn : ℝ) / g.Yd) * δ)
        push_cast at t i1 n3 q ⊢
        linarith
      have bE : Rp g.D Ex (eexp γ ((g.Yn : ℝ) / g.Yd)) := by
        have eθ : I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ) =
            I * ((γ * ((g.Yn : ℝ) / g.Yd) : ℝ) : ℂ) := by push_cast; ring
        rw [eθ] at bθ
        have := bexpI_sound hD hKe bθ hEx
        rw [← eθ] at this
        exact this
      -- the ball for the triangle weight
      have htri : tri ((g.TTn : ℝ) / g.TTd) γ = 1 - γ * g.TTd / g.TTn := by
        unfold tri
        rw [abs_of_pos hγpos, max_eq_right]
        · field_simp
        · rw [sub_nonneg, div_le_one (by positivity)]; exact hγT.le
      have bT : Rp g.D (triBall g p) ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) := by
        unfold Rp Ap triBall
        dsimp only
        have i1 := abs_div_sub_natDiv_le (g.D * p.Tn * g.TTd) (Nat.mul_pos hTd hTTn)
        generalize g.D * p.Tn * g.TTd / (g.Td * g.TTn) = C at i1 ⊢
        have q := real_div_le_nat_div_succ (g.D * g.TTd) (Nat.mul_pos hDl hTTn)
        generalize g.D * g.TTd / (g.Dl * g.TTn) = C2 at q ⊢
        have e : (g.D : ℂ) * ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) -
            gz (((g.D : ℤ) - (C : ℤ), 0) : GI) =
            (((C : ℝ) - ((g.D * p.Tn * g.TTd : ℕ) : ℝ) / ((g.Td * g.TTn : ℕ) : ℝ) -
              (g.D : ℝ) * ((g.TTd : ℝ) / g.TTn) * δ : ℝ) : ℂ) := by
          rw [htri, ← hγ]; simp only [gz]; push_cast; ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        have n3 := abs_mul_le_div (c := (g.D : ℝ) * ((g.TTd : ℝ) / g.TTn)) hδb
        have e3 : |(g.D : ℝ) * ((g.TTd : ℝ) / g.TTn)| / g.Dl =
            ((g.D * g.TTd : ℕ) : ℝ) / ((g.Dl * g.TTn : ℕ) : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos hDr, abs_of_pos hTTdr, abs_of_pos hTTnr]
          push_cast; field_simp
        rw [e3] at n3
        have t := abs_sub ((C : ℝ) - ((g.D * p.Tn * g.TTd : ℕ) : ℝ) / ((g.Td * g.TTn : ℕ) : ℝ))
          ((g.D : ℝ) * ((g.TTd : ℝ) / g.TTn) * δ)
        rw [abs_sub_comm] at i1
        push_cast at t i1 n3 q ⊢
        linarith
      have bF := (bU.mul hD bE).mul hD bT
      generalize bmul g.D (bmul g.D U Ex) (triBall g p) = Bt at bF hlo
      unfold Rp Ap at bF
      have e0 : (g.D : ℂ) * (1 / (rho γ * deriv riemannZeta (rho γ)) *
            eexp γ ((g.Yn : ℝ) / g.Yd) * ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ)) =
          (((g.D : ℝ) * tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) *
            (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)) := by
        unfold res; push_cast; ring
      rw [e0] at bF
      have hre := (Complex.abs_re_le_norm _).trans bF
      rw [Complex.sub_re, Complex.re_ofReal_mul] at hre
      have e5 : (gz Bt.1).re = (Bt.1.1 : ℝ) := by simp [gz]
      rw [e5] at hre
      have hlo' : (p.lo : ℝ) ≤ 2 * ((Bt.1.1 : ℝ) - (Bt.2 : ℝ)) := by exact_mod_cast hlo
      have hre' := (abs_le.mp hre).1
      refine ⟨γ, ?_, hγpos, hγT, hz, right_ne_zero_of_mul hW0, ?_⟩
      · rw [← hγ, add_sub_cancel_left]; exact hδb
      · linarith

theorem fineChk_sound {g : FG} {p : FP} (hlogs : ∀ x ∈ g.logs, LogValid g.D x)
    (hbs : BernList 2 g.bs) (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (h : fineChk g p = true) : ∃ γ : ℝ, FineOK g p γ := by
  unfold fineChk at h
  cases hz : zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    exact fineStep_sound ⟨hD, hR, hne, hT⟩ h

end MertensDisproof
