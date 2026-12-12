module

public import MertensDisproof.MertensDisproofFine
public import MertensDisproof.MertensDisproofTables

@[expose] public section

/-!
# Assembling the certificate

From a list of coarse cells covering `[0, T]`, a list of fine cells (one per zero), and a few
rational comparisons linking the two, we get the set of zeros required by Ingham's method and a
lower bound for the exponential sum, hence large values of `|M(x)| / √x`.
-/

namespace MertensDisproof

open Complex Metric Set

/-! ### Conjugation symmetry -/

theorem rho_neg (γ : ℝ) : rho (-γ) = (starRingEnd ℂ) (rho γ) :=
  Complex.ext (by rw [Complex.conj_re, rho_re, rho_re])
    (by rw [Complex.conj_im, rho_im, rho_im])

theorem dist_rho (a b : ℝ) : dist (rho a) (rho b) = |a - b| := by
  rw [dist_eq_norm]
  have e : rho a - rho b = I * ((a - b : ℝ) : ℂ) := by unfold rho; push_cast; ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem deriv_zeta_conj (s : ℂ) :
    deriv riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv riemannZeta s) := by
  have h : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext z
    simp only [Function.comp_apply]
    rw [riemannZeta_conj, Complex.conj_conj]
  have h2 := congrFun (deriv_conj_conj (f := riemannZeta)) ((starRingEnd ℂ) s)
  rw [h] at h2
  simpa using h2

theorem res_neg (γ : ℝ) : res (-γ) = (starRingEnd ℂ) (res γ) := by
  unfold res
  rw [rho_neg, deriv_zeta_conj]
  simp only [map_div₀, map_mul, map_one]

theorem eexp_neg (γ y : ℝ) : eexp (-γ) y = (starRingEnd ℂ) (eexp γ y) := by
  show cexp (I * ((-γ : ℝ) : ℂ) * (y : ℂ)) = (starRingEnd ℂ) (cexp (I * (γ : ℂ) * (y : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The summand of the exponential sum. -/
noncomputable def stm (T y γ : ℝ) : ℂ := (tri T γ : ℂ) * (res γ * eexp γ y)

theorem stm_neg (T y γ : ℝ) : stm T y (-γ) = (starRingEnd ℂ) (stm T y γ) := by
  unfold stm
  rw [tri_neg, res_neg, eexp_neg]
  simp only [map_mul, Complex.conj_ofReal]

theorem stm_re (T y γ : ℝ) : (stm T y γ).re = tri T γ * (res γ * eexp γ y).re := by
  unfold stm
  rw [Complex.re_ofReal_mul]

/-! ### Lists -/

theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂ l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem nodup_of_forall₂ {α β : Type*} {R : α → α → Prop} {P : α → β → Prop}
    (hsep : ∀ a b x y, R a b → P a x → P b y → x ≠ y) {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') : l.Pairwise R → l'.Nodup := by
  induction h with
  | nil => intro _; exact List.nodup_nil
  | @cons a b l l' hab hrest ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hp.2⟩
    obtain ⟨a', ha', hr⟩ := forall₂_mem_right hrest b hmem
    exact hsep a a' b b (hp.1 a' ha') hab hr rfl

theorem sum_le_of_forall₂ {α : Type*} {P : α → ℝ → Prop} {f : α → ℝ} {h : ℝ → ℝ}
    (hP : ∀ p x, P p x → f p ≤ h x) {l : List α} {l' : List ℝ} (hl : List.Forall₂ P l l') :
    (l.map f).sum ≤ (l'.map h).sum := by
  induction hl with
  | nil => simp
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (hP _ _ hab) ih

/-! ### Separation of the fine centres -/

def sepChk (Td Dl : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a * Dl + 2 * Td < b * Dl) && sepChk Td Dl (b :: l)

theorem sepChk_sound {Td Dl : ℕ} : ∀ l : List ℕ, sepChk Td Dl l = true →
    l.Pairwise (fun a b => a * Dl + 2 * Td < b * Dl)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sepChk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sepChk_sound (b :: l) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · have := (List.pairwise_cons.mp ih).1 x hx
      have h1 := h.1
      linarith

/-! ### The chain of coarse cells -/

/-- The right end (as a fraction) reached by the cells, starting from `cur`. -/
def chainEnd : ℤ × ℕ → List CP → ℤ × ℕ
  | cur, [] => cur
  | cur, c :: cs =>
    if 0 < c.Td * (c.R * c.Q) ∧
        (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) - ((c.W * c.Td : ℕ) : ℤ)) * (cur.2 : ℤ) ≤
          cur.1 * ((c.Td * (c.R * c.Q) : ℕ) : ℤ) then
      chainEnd (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ), c.Td * (c.R * c.Q)) cs
    else chainEnd cur cs

theorem chain_sound : ∀ (cs : List CP) (cur : ℤ × ℕ), 0 < cur.2 →
    0 < (chainEnd cur cs).2 ∧ ∀ t : ℝ, (cur.1 : ℝ) / cur.2 < t →
      t ≤ ((chainEnd cur cs).1 : ℝ) / (chainEnd cur cs).2 →
      ∃ c ∈ cs, 0 < c.Td ∧ |t - (c.Tn : ℝ) / c.Td| * ((c.R : ℝ) * c.Q) ≤ c.W := by
  intro cs
  induction cs with
  | nil =>
    intro cur hcur
    refine ⟨hcur, fun t h1 h2 => ?_⟩
    simp only [chainEnd] at h2
    linarith
  | cons c cs ih =>
    intro cur hcur
    unfold chainEnd
    split_ifs with hc
    · obtain ⟨hden, hle⟩ := hc
      obtain ⟨i1, i2⟩ := ih (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ), c.Td * (c.R * c.Q)) hden
      refine ⟨i1, fun t h1 h2 => ?_⟩
      have hTd : 0 < c.Td := Nat.pos_of_mul_pos_right hden
      have hRQ : 0 < c.R * c.Q := Nat.pos_of_mul_pos_left hden
      have hTdr : (0 : ℝ) < c.Td := by exact_mod_cast hTd
      have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by exact_mod_cast hRQ
      have hcr : (0 : ℝ) < cur.2 := by exact_mod_cast hcur
      by_cases hhi : t ≤ (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ) : ℝ) /
          ((c.Td * (c.R * c.Q) : ℕ) : ℝ)
      · refine ⟨c, List.mem_cons_self, hTd, ?_⟩
        have hle' : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) * cur.2 ≤
            (cur.1 : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) := by exact_mod_cast hle
        have hlo : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) <
            t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) := by
          have a1 : (cur.1 : ℝ) < t * cur.2 := (div_lt_iff₀ hcr).mp h1
          have a2 := mul_lt_mul_of_pos_right a1 (mul_pos hTdr hRQr)
          have a3 : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) * cur.2 <
              t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) * cur.2 := by linarith
          exact lt_of_mul_lt_mul_right a3 hcr.le
        have hhi' : t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) ≤
            (c.Tn : ℝ) * ((c.R : ℝ) * c.Q) + (c.W : ℝ) * c.Td := by
          push_cast at hhi
          exact (le_div_iff₀ (mul_pos hTdr hRQr)).mp hhi
        have e : (t - (c.Tn : ℝ) / c.Td) * ((c.R : ℝ) * c.Q) =
            (t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) - (c.Tn : ℝ) * ((c.R : ℝ) * c.Q)) / c.Td := by
          field_simp
        rw [← abs_of_pos hRQr, ← abs_mul, e, abs_div, abs_of_pos hTdr, div_le_iff₀ hTdr, abs_le]
        constructor <;> linarith
      · exact
          let ⟨c', hc', h'⟩ := i2 t (by push_cast at hhi ⊢; exact not_le.mp hhi) h2
          ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    · obtain ⟨i1, i2⟩ := ih cur hcur
      refine ⟨i1, fun t h1 h2 => ?_⟩
      obtain ⟨c', hc', h'⟩ := i2 t h1 h2
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-! ### Linking the holes to the fine zeros -/

/-- Every hole of the cell contains the uncertainty interval of one of the fine centres. -/
def linkChk (Td Dl : ℕ) (tns : List ℕ) (c : CP) : Bool :=
  c.items.all fun it => !it.2.2 || tns.any fun tn =>
    decide ((((tn * (c.Td * (c.R * c.Q)) : ℕ) : ℤ) -
        (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) + it.1 * (c.Td : ℤ)) * (Td : ℤ)).natAbs * Dl +
      Td * (c.Td * (c.R * c.Q)) ≤ it.2.1 * (c.Td * Td * Dl))

theorem linkChk_sound {Td Dl : ℕ} {tns : List ℕ} {c : CP} (hTd : 0 < Td) (hDl : 0 < Dl)
    (hcTd : 0 < c.Td) (hR : 0 < c.R) (hQ : 0 < c.Q) (h : linkChk Td Dl tns c = true)
    {it : ℤ × ℕ × Bool} (hit : it ∈ c.items) (hh : it.2.2 = true) :
    ∃ tn ∈ tns, |(tn : ℝ) / Td - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))| +
      1 / (Dl : ℝ) ≤ (it.2.1 : ℝ) / ((c.R : ℝ) * c.Q) := by
  unfold linkChk at h
  have h1 := List.all_eq_true.mp h it hit
  rw [hh] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  obtain ⟨tn, htn, h2⟩ := List.any_eq_true.mp h1
  have h3 := of_decide_eq_true h2
  refine ⟨tn, htn, ?_⟩
  have hTdr : (0 : ℝ) < Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < Dl := by exact_mod_cast hDl
  have hcTdr : (0 : ℝ) < c.Td := by exact_mod_cast hcTd
  have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  generalize hX : ((tn * (c.Td * (c.R * c.Q)) : ℕ) : ℤ) -
      (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) + it.1 * (c.Td : ℤ)) * (Td : ℤ) = X at h3
  have hXr : (X : ℝ) = (tn : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) -
      ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) + (it.1 : ℝ) * c.Td) * Td := by
    rw [← hX]; push_cast; ring
  have h3r : |(X : ℝ)| * Dl + (Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) ≤
      (it.2.1 : ℝ) * ((c.Td : ℝ) * Td * Dl) := by
    have : ((X.natAbs * Dl + Td * (c.Td * (c.R * c.Q)) : ℕ) : ℝ) ≤
        ((it.2.1 * (c.Td * Td * Dl) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    exact this
  have e : (tn : ℝ) / Td - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)) =
      (X : ℝ) / ((Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q))) := by
    rw [hXr]; field_simp
  have hden : (0 : ℝ) < (Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) :=
    mul_pos hTdr (mul_pos hcTdr hRQr)
  rw [e, abs_div, abs_of_pos hden, div_add_div _ _ hden.ne' hDlr.ne',
    div_le_div_iff₀ (mul_pos hden hDlr) hRQr]
  have := mul_le_mul_of_nonneg_right h3r hRQr.le
  nlinarith [this]

/-! ### The combinatorial check and the main theorem -/

def glueChk (g : FG) (fps : List FP) (cells : List CP) (start : ℤ × ℕ) (cn cd : ℕ) : Bool :=
  decide (0 < g.D ∧ 0 < g.Td ∧ 0 < g.Dl ∧ 0 < g.TTn ∧ 0 < g.TTd ∧ 0 < cd ∧ start.1 < 0 ∧
      0 < start.2) &&
    sepChk g.Td g.Dl (fps.map FP.Tn) &&
    decide ((g.TTn : ℤ) * ((chainEnd start cells).2 : ℤ) ≤
      (chainEnd start cells).1 * (g.TTd : ℤ)) &&
    decide ((cn : ℤ) * (g.D : ℤ) < (fps.map FP.lo).sum * (cd : ℤ))

theorem fineOK_sep {g : FG} (hTd : 0 < g.Td) (hDl : 0 < g.Dl) {a b : FP} {x y : ℝ}
    (hR : a.Tn * g.Dl + 2 * g.Td < b.Tn * g.Dl) (ha : FineOK g a x) (hb : FineOK g b y) :
    x ≠ y := by
  have hTdr : (0 : ℝ) < g.Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < g.Dl := by exact_mod_cast hDl
  have h1 := (abs_le.mp ha.1).2
  have h2 := (abs_le.mp hb.1).1
  have hRr : (a.Tn : ℝ) * g.Dl + 2 * g.Td < (b.Tn : ℝ) * g.Dl := by exact_mod_cast hR
  have h3 : (a.Tn : ℝ) / g.Td + 2 * (1 / (g.Dl : ℝ)) < (b.Tn : ℝ) / g.Td := by
    rw [mul_one_div, div_add_div _ _ hTdr.ne' hDlr.ne', div_lt_div_iff₀ (mul_pos hTdr hDlr) hTdr]
    nlinarith
  intro hxy
  rw [hxy] at h1
  linarith

/-- The zeros `±γ`, `γ ∈ gs`. -/
noncomputable def zset (gs : List ℝ) : Finset ℝ := by
  classical exact gs.toFinset ∪ gs.toFinset.image (fun x => -x)

theorem mem_zset {gs : List ℝ} {t : ℝ} : t ∈ zset gs ↔ t ∈ gs ∨ -t ∈ gs := by
  classical
  unfold zset
  rw [Finset.mem_union, List.mem_toFinset, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · right; rw [neg_neg]; exact List.mem_toFinset.mp ha
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-t, List.mem_toFinset.mpr h, neg_neg t⟩

theorem zeroSet_zset {T : ℝ} {gs : List ℝ}
    (hpos : ∀ γ ∈ gs, 0 < γ ∧ γ < T ∧ riemannZeta (rho γ) = 0 ∧ deriv riemannZeta (rho γ) ≠ 0)
    (key : ∀ t : ℝ, 0 ≤ t → t ≤ T → riemannZeta (rho t) = 0 → t ∈ gs) : ZeroSet T (zset gs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · obtain ⟨a, b, -, -⟩ := hpos γ h
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨a, b, -, -⟩ := hpos (-γ) h
      rw [abs_lt]; constructor <;> linarith
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · exact (hpos γ h).2.2.1
    · have := (hpos (-γ) h).2.2.1
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, riemannZeta_conj, this, map_zero]
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · exact (hpos γ h).2.2.2
    · have := (hpos (-γ) h).2.2.2
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, deriv_zeta_conj]
      intro h0
      exact this ((map_eq_zero _).mp h0)
  · intro t ht h0
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    by_cases htn : 0 ≤ t
    · exact mem_zset.mpr (Or.inl (key t htn ht2 h0))
    · have h0' : riemannZeta (rho (-t)) = 0 := by
        rw [rho_neg, riemannZeta_conj, h0, map_zero]
      exact mem_zset.mpr (Or.inr (key (-t) (by linarith) (by linarith) h0'))

theorem ssum_zset (T y : ℝ) {gs : List ℝ} (hnodup : gs.Nodup) (hpos : ∀ γ ∈ gs, 0 < γ) :
    (Ssum (tri T) (zset gs) y).re =
      (gs.map fun γ => 2 * (tri T γ * (res γ * eexp γ y).re)).sum := by
  classical
  have hdisj : Disjoint gs.toFinset (gs.toFinset.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp h2
    have a := hpos _ (List.mem_toFinset.mp h1)
    have b := hpos _ (List.mem_toFinset.mp hγ')
    linarith
  have e1 : Ssum (tri T) (zset gs) y =
      ∑ γ ∈ gs.toFinset ∪ gs.toFinset.image (fun x => -x), stm T y γ := by
    unfold Ssum zset stm
    rfl
  have e2 : ∑ γ ∈ gs.toFinset.image (fun x => -x), stm T y γ =
      ∑ γ ∈ gs.toFinset, (starRingEnd ℂ) (stm T y γ) := by
    rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun γ _ => stm_neg T y γ
  rw [e1, Finset.sum_union hdisj, e2, ← Finset.sum_add_distrib, Complex.re_sum,
    ← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Complex.add_re, Complex.conj_re, stm_re]
  ring

/-- Zeros with nonnegative ordinate up to the end of the chain are among the fine zeros. -/
theorem complete_nonneg {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2)
    (h0 : riemannZeta (rho t) = 0) : t ∈ gs := by
  obtain ⟨hend, hcover⟩ := chain_sound cells start hs2
  have hs2r : (0 : ℝ) < start.2 := by exact_mod_cast hs2
  have hstart : (start.1 : ℝ) / start.2 < t := by
    have : (start.1 : ℝ) < 0 := by exact_mod_cast hs1
    have : (start.1 : ℝ) / start.2 < 0 := div_neg_of_neg_of_pos this hs2r
    linarith
  obtain ⟨c, hc, hcTd, hct⟩ := hcover t hstart htT
  obtain ⟨hR, hQ, g1, g2⟩ := coarseChk_sound hcl hcb hcbb (hcoarse c hc)
  obtain ⟨it, hit, hh, hitb⟩ := g1 t hct h0
  have hinj := g2 it hit hh
  obtain ⟨tn, htn, hl⟩ := linkChk_sound hTd hDl hcTd hR hQ (hlink c hc) hit hh
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htn
  obtain ⟨γ, hγ, hpγ⟩ := forall₂_mem_left hgs p hp
  have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  have m1 : rho γ ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)))
      ((it.2.1 : ℝ) / ((c.R : ℝ) * c.Q)) := by
    rw [mem_closedBall, dist_rho]
    have a1 := hpγ.1
    have a2 := abs_sub_le γ ((p.Tn : ℝ) / g.Td)
      ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))
    linarith
  have m2 : rho t ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)))
      ((it.2.1 : ℝ) / ((c.R : ℝ) * c.Q)) := by
    rw [mem_closedBall, dist_rho]
    have e : t - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)) =
        ((t - (c.Tn : ℝ) / c.Td) * ((c.R : ℝ) * c.Q) - (it.1 : ℝ)) / ((c.R : ℝ) * c.Q) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hRQr]
    exact div_le_div_of_nonneg_right hitb hRQr.le
  have heq := hinj m2 m1 (by rw [h0, hpγ.2.2.2.1])
  have := congrArg Complex.im heq
  rw [rho_im, rho_im] at this
  rw [this]
  exact hγ

theorem glue {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ p ∈ fps, fineChk g p = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hglue : glueChk g fps cells start cn cd = true) :
    ∃ Q : Finset ℝ, ZeroSet ((g.TTn : ℝ) / g.TTd) Q ∧
      (cn : ℝ) / cd < (Ssum (tri ((g.TTn : ℝ) / g.TTd)) Q ((g.Yn : ℝ) / g.Yd)).re := by
  unfold glueChk at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨⟨⟨hpos, hsep⟩, hchain⟩, hsum⟩ := hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hpos
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hcdr : (0 : ℝ) < cd := by exact_mod_cast hcd
  obtain ⟨gs, hgs⟩ := exists_forall₂ fps fun p hp => fineChk_sound hfl hfb hfbb (hfine p hp)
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
  refine ⟨zset gs, zeroSet_zset hpos' fun t ht0 htT h0 =>
    complete_nonneg hcl hcb hcbb hcoarse hlink hTd hDl hs1 hs2 hgs ht0 (htT.trans hTend) h0, ?_⟩
  rw [ssum_zset _ _ hnodup fun γ hγ => (hpos' γ hγ).1]
  have hle := sum_le_of_forall₂ (P := FineOK g) (f := fun p => (p.lo : ℝ))
    (h := fun γ => (g.D : ℝ) * (2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)))
    (fun p x hp => hp.2.2.2.2.2) hgs
  rw [List.sum_map_mul_left] at hle
  have hcast : (fps.map fun p => (p.lo : ℝ)).sum = (((fps.map FP.lo).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hcast] at hle
  have hsumr : (cn : ℝ) * g.D < (((fps.map FP.lo).sum : ℤ) : ℝ) * cd := by exact_mod_cast hsum
  rw [div_lt_iff₀ hcdr]
  have := mul_le_mul_of_nonneg_right hle hcdr.le
  generalize (gs.map fun γ => 2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)).sum = S at this ⊢
  have h5 : (cn : ℝ) * g.D < S * cd * g.D := by linarith
  exact lt_of_mul_lt_mul_right h5 hDr.le

/-- Large values of `|M(x)| / √x` from a checked certificate. -/
theorem mertens_large_of_cert {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ p ∈ fps, fineChk g p = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hglue : glueChk g fps cells start cn cd = true) (X : ℝ) :
    ∃ x : ℝ, X < x ∧ (cn : ℝ) / cd * √x < |(mertens x : ℝ)| := by
  obtain ⟨Q, hQ, hS⟩ := glue hfl hfb hfbb hcl hcb hcbb hfine hcoarse hlink hglue
  unfold glueChk at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hglue.1.1.1
  have hT : (0 : ℝ) < (g.TTn : ℝ) / g.TTd := by
    have h1 : (0 : ℝ) < g.TTn := by exact_mod_cast hTTn
    have h2 : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
    positivity
  exact mertens_large_of_witness hT hQ (lt_of_lt_of_le hS (le_abs_self _)) X

end MertensDisproof
