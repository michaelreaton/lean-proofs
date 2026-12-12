module

public import MertensDisproof.MertensDisproofGlue
public import MertensDisproof.MertensDisproofOneSided

@[expose] public section

/-!
# Signed large values of the Mertens function from a checked certificate

`fineChkB` is `fineChk` with an upper bound for the term of the zero added to the lower bound, so
that a list of checked cells bounds the exponential sum from above as well.  With the one-sided
inequality `ingham_mertens_one_sided` this gives

* `mertens_frequently_gt_of_cert`: `M(x) > (cn/cd) √x` for arbitrarily large `x`;
* `mertens_frequently_lt_of_cert`: `M(x) < -(cn/cd) √x` for arbitrarily large `x`.

The proof of `fineStepB_sound` repeats that of `fineStep_sound` up to its last step.
-/

namespace MertensDisproof

open Complex Metric Set

/-! ### The two-sided fine check -/

def fineTailB (lo hi : ℤ) (b : Ball) : Bool :=
  decide (lo ≤ 2 * (b.1.1 - (b.2 : ℤ)) ∧ 2 * (b.1.1 + (b.2 : ℤ)) ≤ hi)

def fineStepB (g : FG) (p : FP) (hi : ℤ) (E B2 : ℕ) (bv : (GI × ℕ) × (GI × ℕ)) : Bool :=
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
      | some Ex => fineTailB p.lo hi (bmul g.D (bmul g.D U Ex) (triBall g p)))

def fineChkB (g : FG) (p : FP) (hi : ℤ) : Bool :=
  match zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => false
  | some r => fineStepB g p hi r.2 (maj3 1 2 r.1).2.2 (bev2 0 1 r.1)

/-- What a two-sided fine cell certifies about its zero `γ`. -/
def FineOKB (g : FG) (p : FP) (hi : ℤ) (γ : ℝ) : Prop :=
  FineOK g p γ ∧ (g.D : ℝ) *
    (2 * (tri ((g.TTn : ℝ) / g.TTd) γ * (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)) ≤ (hi : ℝ)

theorem fineStepB_sound {g : FG} {p : FP} {hi : ℤ} {cs : List GI} {E : ℕ}
    (hE : Encl g.D g.R p.Tn g.Td cs E)
    (h : fineStepB g p hi E (maj3 1 2 cs).2.2 (bev2 0 1 cs) = true) :
    ∃ γ : ℝ, FineOKB g p hi γ := by
  unfold fineStepB at h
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
            ((bmul g.D (bmul g.D U Ex) (triBall g p)).2 : ℤ)) ∧
          2 * ((bmul g.D (bmul g.D U Ex) (triBall g p)).1.1 +
            ((bmul g.D (bmul g.D U Ex) (triBall g p)).2 : ℤ)) ≤ hi := of_decide_eq_true hm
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
      have hlo' : (p.lo : ℝ) ≤ 2 * ((Bt.1.1 : ℝ) - (Bt.2 : ℝ)) := by exact_mod_cast hlo.1
      have hhi' : 2 * ((Bt.1.1 : ℝ) + (Bt.2 : ℝ)) ≤ (hi : ℝ) := by exact_mod_cast hlo.2
      have hre' := (abs_le.mp hre).1
      have hre'' := (abs_le.mp hre).2
      refine ⟨γ, ⟨?_, hγpos, hγT, hz, right_ne_zero_of_mul hW0, ?_⟩, ?_⟩
      · rw [← hγ, add_sub_cancel_left]; exact hδb
      · linarith
      · linarith

theorem fineChkB_sound {g : FG} {p : FP} {hi : ℤ} (hlogs : ∀ x ∈ g.logs, LogValid g.D x)
    (hbs : BernList 2 g.bs) (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (h : fineChkB g p hi = true) : ∃ γ : ℝ, FineOKB g p hi γ := by
  unfold fineChkB at h
  cases hz : zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    exact fineStepB_sound ⟨hD, hR, hne, hT⟩ h

/-! ### The zero set of a certificate -/

theorem sum_ge_of_forall₂ {α : Type*} {P : α → ℝ → Prop} {f : α → ℝ} {h : ℝ → ℝ}
    (hP : ∀ p x, P p x → h x ≤ f p) {l : List α} {l' : List ℝ} (hl : List.Forall₂ P l l') :
    (l'.map h).sum ≤ (l.map f).sum := by
  induction hl with
  | nil => simp
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (hP _ _ hab) ih

/-- The zeros located by the fine cells are distinct, positive, and, with their mirror images,
all the zeros on the critical line up to height `TTn / TTd`. -/
theorem cert_zeroSet {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hTTd : 0 < g.TTd) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hsep : sepChk g.Td g.Dl (fps.map FP.Tn) = true)
    (hchain : (g.TTn : ℤ) * ((chainEnd start cells).2 : ℤ) ≤
      (chainEnd start cells).1 * (g.TTd : ℤ))
    (hgs : List.Forall₂ (FineOK g) fps gs) :
    gs.Nodup ∧ (∀ γ ∈ gs, 0 < γ) ∧ ZeroSet ((g.TTn : ℝ) / g.TTd) (zset gs) := by
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hnodup : gs.Nodup :=
    nodup_of_forall₂ (R := fun a b : FP => a.Tn * g.Dl + 2 * g.Td < b.Tn * g.Dl)
      (fun a b x y hR ha hb => fineOK_sep hTd hDl hR ha hb) hgs
      (List.pairwise_map.mp (sepChk_sound _ hsep))
  have hmem : ∀ γ ∈ gs, ∃ p ∈ fps, FineOK g p γ := forall₂_mem_right hgs
  have hpos' : ∀ γ ∈ gs, 0 < γ ∧ γ < (g.TTn : ℝ) / g.TTd ∧ riemannZeta (rho γ) = 0 ∧
      deriv riemannZeta (rho γ) ≠ 0 := by
    intro γ hγ
    obtain ⟨p, -, hp⟩ := hmem γ hγ
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hend := (chain_sound cells start hs2).1
  have hendr : (0 : ℝ) < (chainEnd start cells).2 := by exact_mod_cast hend
  have hchr : (g.TTn : ℝ) * (chainEnd start cells).2 ≤
      ((chainEnd start cells).1 : ℝ) * g.TTd := by exact_mod_cast hchain
  have hTend : (g.TTn : ℝ) / g.TTd ≤
      ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2 := by
    rw [div_le_div_iff₀ hTTdr hendr]; exact hchr
  exact ⟨hnodup, fun γ hγ => (hpos' γ hγ).1, zeroSet_zset hpos' fun t ht0 htT h0 =>
    complete_nonneg hcl hcb hcbb hcoarse hlink hTd hDl hs1 hs2 hgs ht0 (htT.trans hTend) h0⟩

/-! ### The upper bound for the sum -/

def glueChkB (g : FG) (fps : List (FP × ℤ)) (cells : List CP) (start : ℤ × ℕ) (cn cd : ℕ) :
    Bool :=
  decide (0 < g.D ∧ 0 < g.Td ∧ 0 < g.Dl ∧ 0 < g.TTn ∧ 0 < g.TTd ∧ 0 < cd ∧ start.1 < 0 ∧
      0 < start.2) &&
    sepChk g.Td g.Dl ((fps.map Prod.fst).map FP.Tn) &&
    decide ((g.TTn : ℤ) * ((chainEnd start cells).2 : ℤ) ≤
      (chainEnd start cells).1 * (g.TTd : ℤ)) &&
    decide ((fps.map Prod.snd).sum * (cd : ℤ) < -((cn : ℤ) * (g.D : ℤ)))

theorem glueB {g : FG} {fps : List (FP × ℤ)} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ q ∈ fps, fineChkB g q.1 q.2 = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl ((fps.map Prod.fst).map FP.Tn) c = true)
    (hglue : glueChkB g fps cells start cn cd = true) :
    ∃ Q : Finset ℝ, ZeroSet ((g.TTn : ℝ) / g.TTd) Q ∧
      (Ssum (tri ((g.TTn : ℝ) / g.TTd)) Q ((g.Yn : ℝ) / g.Yd)).re < -((cn : ℝ) / cd) := by
  unfold glueChkB at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨⟨⟨hpos, hsep⟩, hchain⟩, hsum⟩ := hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hpos
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hcdr : (0 : ℝ) < cd := by exact_mod_cast hcd
  obtain ⟨gs, hgsB⟩ := exists_forall₂ (R := fun (q : FP × ℤ) γ => FineOKB g q.1 q.2 γ) fps
    fun q hq => fineChkB_sound hfl hfb hfbb (hfine q hq)
  have hgs : List.Forall₂ (FineOK g) (fps.map Prod.fst) gs :=
    List.forall₂_map_left_iff.mpr (hgsB.imp fun _ _ h => h.1)
  obtain ⟨hnodup, hgpos, hZ⟩ :=
    cert_zeroSet hcl hcb hcbb hcoarse hlink hTd hDl hTTd hs1 hs2 hsep hchain hgs
  refine ⟨zset gs, hZ, ?_⟩
  rw [ssum_zset _ _ hnodup hgpos]
  have hle := sum_ge_of_forall₂ (P := fun (q : FP × ℤ) γ => FineOKB g q.1 q.2 γ)
    (f := fun q => (q.2 : ℝ))
    (h := fun γ => (g.D : ℝ) * (2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)))
    (fun q x hq => hq.2) hgsB
  rw [List.sum_map_mul_left] at hle
  have hcast : (fps.map fun q => (q.2 : ℝ)).sum = (((fps.map Prod.snd).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hcast] at hle
  have hsumr : (((fps.map Prod.snd).sum : ℤ) : ℝ) * cd < -((cn : ℝ) * g.D) := by
    exact_mod_cast hsum
  generalize (gs.map fun γ => 2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)).sum = S at hle ⊢
  have h4 := mul_le_mul_of_nonneg_right hle hcdr.le
  have h5 : S * cd * g.D < -(cn : ℝ) * g.D := by linarith
  have h6 : S * cd < -(cn : ℝ) := lt_of_mul_lt_mul_right h5 hDr.le
  rw [← neg_div, lt_div_iff₀ hcdr]
  exact h6

/-! ### Signed large values -/

open Filter in
/-- `M(x) > (cn/cd) √x` for arbitrarily large `x`, from a checked certificate. -/
theorem mertens_frequently_gt_of_cert {g : FG} {fps : List FP} {cells : List CP}
    {cD cM cBbn cBbd : ℕ} {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ}
    {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ p ∈ fps, fineChk g p = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hglue : glueChk g fps cells start cn cd = true) :
    ∃ᶠ x : ℝ in atTop, (cn : ℝ) / cd * √x < (mertens x : ℝ) := by
  obtain ⟨Q, hQ, hS⟩ := glue hfl hfb hfbb hcl hcb hcbb hfine hcoarse hlink hglue
  unfold glueChk at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hglue.1.1.1
  have hT : (0 : ℝ) < (g.TTn : ℝ) / g.TTd := by
    have h1 : (0 : ℝ) < g.TTn := by exact_mod_cast hTTn
    have h2 : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
    positivity
  exact mertens_frequently_gt hT hQ hS

open Filter in
/-- `M(x) < -(cn/cd) √x` for arbitrarily large `x`, from a checked certificate. -/
theorem mertens_frequently_lt_of_cert {g : FG} {fps : List (FP × ℤ)} {cells : List CP}
    {cD cM cBbn cBbd : ℕ} {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ}
    {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ q ∈ fps, fineChkB g q.1 q.2 = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl ((fps.map Prod.fst).map FP.Tn) c = true)
    (hglue : glueChkB g fps cells start cn cd = true) :
    ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < -((cn : ℝ) / cd) * √x := by
  obtain ⟨Q, hQ, hS⟩ := glueB hfl hfb hfbb hcl hcb hcbb hfine hcoarse hlink hglue
  unfold glueChkB at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hglue.1.1.1
  have hT : (0 : ℝ) < (g.TTn : ℝ) / g.TTd := by
    have h1 : (0 : ℝ) < g.TTn := by exact_mod_cast hTTn
    have h2 : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
    positivity
  exact mertens_frequently_lt hT hQ hS

end MertensDisproof
