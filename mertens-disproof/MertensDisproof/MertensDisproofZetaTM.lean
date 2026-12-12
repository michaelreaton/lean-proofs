module

public import MertensDisproof.MertensDisproofPoly
public import MertensDisproof.MertensDisproofEM
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# A computable enclosure of the Riemann zeta function on a disc

For `s = s₀ + i v / R` with `v` in the closed unit disc, `zetaTM` computes a polynomial in `v`
with Gaussian-integer coefficients and a radius enclosing `D ζ(s)`.  It uses the Euler–Maclaurin
formula: the Dirichlet partial sum is enumerated through prime factorisations, the correction
terms are multiplied out as polynomials, and the remainder is bounded by `zeta_EM_bound`.
-/

namespace MertensDisproof

open Complex

/-- The point `s₀ + i v / R`. -/
noncomputable def sv (s0 : ℂ) (R : ℕ) (v : ℂ) : ℂ := s0 + I * v / (R : ℂ)

theorem natCast_cpow_neg {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = cexp (-(s * (Real.log n : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log]
  congr 1; ring

theorem cpow_sv {n : ℕ} (hn : 1 ≤ n) (s0 : ℂ) (R : ℕ) (v : ℂ) :
    (n : ℂ) ^ (-(sv s0 R v)) =
      (n : ℂ) ^ (-s0) * cexp (-I * ((Real.log n : ℂ) / (R : ℂ)) * v) := by
  rw [natCast_cpow_neg hn, natCast_cpow_neg hn, ← Complex.exp_add, sv]
  congr 1; ring

/-- A table entry: `p`, a ball for `D p^(-s₀)`, and a ball for `D log p`. -/
structure PE where
  p : ℕ
  c : GI
  e : ℕ
  L : ℤ
  eL : ℕ

def PEvalid (D : ℕ) (s0 : ℂ) (q : PE) : Prop :=
  1 ≤ q.p ∧ Ap q.c q.e ((D : ℂ) * (q.p : ℂ) ^ (-s0)) ∧
    |(D : ℝ) * Real.log q.p - q.L| ≤ (q.eL : ℝ)

/-- A verified logarithm: `p`, and a ball for `D log p`. -/
def LogValid (D : ℕ) (x : ℕ × ℤ × ℕ) : Prop :=
  1 ≤ x.1 ∧ |(D : ℝ) * Real.log x.1 - x.2.1| ≤ (x.2.2 : ℝ)

/-- The table of `p^(-s₀)` from a table of logarithms. -/
def mkTable (D K ms : ℕ) (sc : GI) (es : ℕ) : List (ℕ × ℤ × ℕ) → List PE
  | [] => []
  | x :: xs =>
    match bexp D K ms (bmul D (gneg sc, es) ((x.2.1, 0), x.2.2)) with
    | some y => ⟨x.1, y.1, y.2, x.2.1, x.2.2⟩ :: mkTable D K ms sc es xs
    | none => mkTable D K ms sc es xs

theorem mkTable_sound {D K ms : ℕ} (hD : 0 < D) (hK : 0 < K) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) (logs : List (ℕ × ℤ × ℕ)) (hl : ∀ x ∈ logs, LogValid D x) :
    ∀ q ∈ mkTable D K ms sc es logs, PEvalid D s0 q := by
  induction logs with
  | nil => intro q hq; simp [mkTable] at hq
  | cons x xs ih =>
    intro q hq
    have hx := hl x (List.mem_cons_self)
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    unfold mkTable at hq
    cases hb : bexp D K ms (bmul D (gneg sc, es) ((x.2.1, 0), x.2.2)) with
    | none => rw [hb] at hq; exact ih' q hq
    | some y =>
      rw [hb] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hx.1, ?_, hx.2⟩
        have r1 : Rp D (gneg sc, es) (-s0) := by
          unfold Rp; rw [mul_neg]; exact hs.neg
        have r2 : Rp D ((x.2.1, 0), x.2.2) ((Real.log x.1 : ℝ) : ℂ) := by
          unfold Rp Ap
          have e : (D : ℂ) * ((Real.log x.1 : ℝ) : ℂ) - gz (x.2.1, 0) =
              (((D : ℝ) * Real.log x.1 - x.2.1 : ℝ) : ℂ) := by
            simp only [gz]; push_cast; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs]
          exact hx.2
        have r3 := bexp_sound hD hK (r1.mul hD r2) hb
        unfold Rp at r3
        rw [natCast_cpow_neg hx.1]
        have e2 : -s0 * ((Real.log x.1 : ℝ) : ℂ) = -(s0 * ((Real.log x.1 : ℝ) : ℂ)) := by ring
        rw [e2] at r3
        exact r3
      · exact ih' q hq'

/-! ### The Dirichlet partial sum -/

/-- Add the term `n^(-s)` to the accumulator `(polynomial, radius, mask of visited n)`. -/
def visit (D R d : ℕ) (n : ℕ) (c : GI) (e : ℕ) (L : ℤ) (eL : ℕ) (acc : List GI × ℕ × ℕ) :
    List GI × ℕ × ℕ :=
  if 2 * (L.natAbs + eL) ≤ D * R * (d + 2) ∧ acc.2.2.testBit n = false then
    (padd acc.1 (termTM L eL (D * R) d c e).1, acc.2.1 + (termTM L eL (D * R) d c e).2,
      acc.2.2 ||| 2 ^ n)
  else acc

/-- The accumulator encloses the sum over the list `vis` of visited integers. -/
def SumInv (D R N : ℕ) (s0 : ℂ) (acc : List GI × ℕ × ℕ) (vis : List ℕ) : Prop :=
  vis.Nodup ∧ (∀ m ∈ vis, 1 ≤ m ∧ m < N) ∧
    (∀ m, acc.2.2.testBit m = true ↔ (m = 0 ∨ m ∈ vis)) ∧
      TM acc.1 acc.2.1
        (fun v => (vis.map (fun m : ℕ => (D : ℂ) * (m : ℂ) ^ (-(sv s0 R v)))).sum)

theorem visit_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) {s0 : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hnN : n < N) {c : GI} {e : ℕ} (hc : Ap c e ((D : ℂ) * (n : ℂ) ^ (-s0))) {L : ℤ} {eL : ℕ}
    (hL : |(D : ℝ) * Real.log n - L| ≤ (eL : ℝ)) {acc : List GI × ℕ × ℕ} {vis : List ℕ}
    (hinv : SumInv D R N s0 acc vis) :
    ∃ vis', SumInv D R N s0 (visit D R d n c e L eL acc) vis' := by
  unfold visit
  split_ifs with hcond
  · obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hnot : n ∉ vis := by
      intro hmem
      have := (h3 n).mpr (Or.inr hmem)
      rw [hcond.2] at this
      exact absurd this (by simp)
    refine ⟨n :: vis, List.nodup_cons.mpr ⟨hnot, h1⟩, ?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨hn, hnN⟩
      · exact h2 m hm'
    · intro m
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons]
      rw [h3 m]
      constructor
      · rintro (h | h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h.symm)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
    · have ht := termTM_sound hD hR hL d hcond.1 hc
      have hsum := TM.add h4 ht
      refine hsum.congr ?_
      intro v _
      simp only [List.map_cons, List.sum_cons]
      rw [cpow_sv hn]
      ring
  · exact ⟨vis, hinv⟩

/-- Depth-first enumeration of the products of the primes in the table that are `< N`. -/
def dfs (D R d N : ℕ) :
    ℕ → List PE → ℕ → GI → ℕ → ℤ → ℕ → (List GI × ℕ × ℕ) → (List GI × ℕ × ℕ)
  | 0, _, _, _, _, _, _, acc => acc
  | _ + 1, [], _, _, _, _, _, acc => acc
  | f + 1, q :: ps, n, c, e, L, eL, acc =>
    if n * q.p < N then
      dfs D R d N f ps n c e L eL
        (dfs D R d N f (q :: ps) (n * q.p) (gdiv (gmul c q.c) D)
          ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3) (L + q.L) (eL + q.eL)
          (visit D R d (n * q.p) (gdiv (gmul c q.c) D)
            ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3) (L + q.L) (eL + q.eL) acc))
    else acc

theorem dfs_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) {s0 : ℂ} (f : ℕ) :
    ∀ (ps : List PE) (n : ℕ) (c : GI) (e : ℕ) (L : ℤ) (eL : ℕ) (acc : List GI × ℕ × ℕ)
      (vis : List ℕ), 1 ≤ n → Ap c e ((D : ℂ) * (n : ℂ) ^ (-s0)) →
      |(D : ℝ) * Real.log n - L| ≤ (eL : ℝ) → (∀ q ∈ ps, PEvalid D s0 q) →
      SumInv D R N s0 acc vis → ∃ vis', SumInv D R N s0 (dfs D R d N f ps n c e L eL acc) vis' := by
  induction f with
  | zero => intro ps n c e L eL acc vis _ _ _ _ hinv; exact ⟨vis, by simpa [dfs] using hinv⟩
  | succ f ih =>
    intro ps n c e L eL acc vis hn hc hL hps hinv
    cases ps with
    | nil => exact ⟨vis, by simpa [dfs] using hinv⟩
    | cons q ps =>
      unfold dfs
      split_ifs with hlt
      · obtain ⟨hq1, hq2, hq3⟩ := hps q List.mem_cons_self
        have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        have hn' : 1 ≤ n * q.p := Nat.mul_pos hn hq1
        have hc' : Ap (gdiv (gmul c q.c) D) ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3)
            ((D : ℂ) * ((n * q.p : ℕ) : ℂ) ^ (-s0)) := by
          have h1 := (hc.mul hq2).div hD
          have e1 : ((n * q.p : ℕ) : ℂ) ^ (-s0) = (n : ℂ) ^ (-s0) * (q.p : ℂ) ^ (-s0) := by
            rw [natCast_cpow_neg hn', natCast_cpow_neg hn, natCast_cpow_neg hq1,
              ← Complex.exp_add]
            congr 1
            have : Real.log ((n * q.p : ℕ) : ℝ) = Real.log n + Real.log q.p := by
              rw [Nat.cast_mul]
              exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
                (Nat.cast_ne_zero.mpr (by omega))
            rw [this]; push_cast; ring
          have e2 : (D : ℂ) * ((n * q.p : ℕ) : ℂ) ^ (-s0) =
              (D : ℂ) * (n : ℂ) ^ (-s0) * ((D : ℂ) * (q.p : ℂ) ^ (-s0)) / (D : ℂ) := by
            rw [e1]; field_simp
          rw [e2]; exact h1
        have hL' : |(D : ℝ) * Real.log ((n * q.p : ℕ) : ℝ) - ((L + q.L : ℤ) : ℝ)| ≤
            ((eL + q.eL : ℕ) : ℝ) := by
          have : Real.log ((n * q.p : ℕ) : ℝ) = Real.log n + Real.log q.p := by
            rw [Nat.cast_mul]
            exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
              (Nat.cast_ne_zero.mpr (by omega))
          rw [this]
          have e3 : (D : ℝ) * (Real.log n + Real.log q.p) - ((L + q.L : ℤ) : ℝ) =
              ((D : ℝ) * Real.log n - L) + ((D : ℝ) * Real.log q.p - q.L) := by
            push_cast; ring
          rw [e3]
          push_cast
          exact (abs_add_le _ _).trans (add_le_add hL hq3)
        obtain ⟨vis1, hv1⟩ := visit_sound (d := d) hD hR hn' hlt hc' hL' hinv
        obtain ⟨vis2, hv2⟩ := ih (q :: ps) _ _ _ _ _ _ vis1 hn' hc' hL' hps hv1
        exact ih ps n c e L eL _ vis2 hn hc hL
          (fun y hy => hps y (List.mem_cons_of_mem _ hy)) hv2
      · exact ⟨vis, hinv⟩

/-- The enclosure of `∑_{1 ≤ n < N} D n^(-s)` together with the mask of visited `n`. -/
def mainSum (D R d N fuel : ℕ) (ps : List PE) : List GI × ℕ × ℕ :=
  dfs D R d N fuel ps 1 ((D : ℤ), 0) 0 0 0 (visit D R d 1 ((D : ℤ), 0) 0 0 0 ([], 0, 1))

theorem mainSum_sound {D R d N fuel : ℕ} (hD : 0 < D) (hR : 0 < R) (hN : 1 < N) {s0 : ℂ}
    {ps : List PE} (hps : ∀ q ∈ ps, PEvalid D s0 q)
    (hmask : (mainSum D R d N fuel ps).2.2 = 2 ^ N - 1) :
    TM (mainSum D R d N fuel ps).1 (mainSum D R d N fuel ps).2.1
      (fun v => ∑ n ∈ Finset.Ico 1 N, (D : ℂ) * (n : ℂ) ^ (-(sv s0 R v))) := by
  have h0 : SumInv D R N s0 ([], 0, 1) [] := by
    refine ⟨List.nodup_nil, by simp, ?_, ?_⟩
    · intro m
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · intro v _; simp
  have hc1 : Ap ((D : ℤ), 0) 0 ((D : ℂ) * ((1 : ℕ) : ℂ) ^ (-s0)) := by
    simp [Ap, gz]
  have hL1 : |(D : ℝ) * Real.log ((1 : ℕ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ ((0 : ℕ) : ℝ) := by simp
  obtain ⟨vis1, hv1⟩ := visit_sound (d := d) hD hR (le_refl 1) hN hc1 hL1 h0
  obtain ⟨vis, hv⟩ := dfs_sound (d := d) (N := N) hD hR fuel ps 1 _ _ _ _ _ vis1 (le_refl 1)
    hc1 hL1 hps hv1
  obtain ⟨g1, g2, g3, g4⟩ := hv
  have hmem : ∀ m, m ∈ vis ↔ m ∈ Finset.Ico 1 N := by
    intro m
    rw [Finset.mem_Ico]
    constructor
    · exact g2 m
    · rintro ⟨hm1, hm2⟩
      have := (g3 m)
      change (mainSum D R d N fuel ps).2.2.testBit m = true ↔ _ at this
      rw [hmask, Nat.testBit_two_pow_sub_one] at this
      rcases this.mp (by simpa using hm2) with h | h
      · omega
      · exact h
  have hfin : vis.toFinset = Finset.Ico 1 N := by
    ext m; rw [List.mem_toFinset]; exact hmem m
  refine TM.congr g4 ?_
  intro v _
  rw [← hfin, List.sum_toFinset _ g1]

/-! ### The Euler–Maclaurin correction -/

theorem abs_div_sub_natDiv_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    |(a : ℝ) / b - ((a / b : ℕ) : ℝ)| ≤ 1 := by
  have h1 := real_div_le_nat_div_succ a hb
  have h2 : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
  rw [abs_le]; constructor <;> linarith

theorem TM.smulN {a : List GI} {E : ℕ} {F : ℂ → ℂ} (h : TM a E F) (n : ℕ) :
    TM (a.map (gsmul (n : ℤ))) (n * E) (fun v => (n : ℂ) * F v) := by
  intro v hv
  rw [gpev_map_gsmul, Int.cast_natCast, ← mul_sub, norm_mul, Complex.norm_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)

/-- The model of `D (s + j) / N`. -/
def xlin (D R N : ℕ) (sc : GI) (j : ℕ) : List GI :=
  [gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N, (0, ((D / (R * N) : ℕ) : ℤ))]

theorem xlin_sound {D R N : ℕ} (hR : 0 < R) (hN : 0 < N) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) (j : ℕ) :
    TM (xlin D R N sc j) (es / N + 4) (fun v => (D : ℂ) * ((sv s0 R v + j) / (N : ℂ))) := by
  intro v hv
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : Ap (sc.1 + ((j * D : ℕ) : ℤ), sc.2) es ((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) := by
    unfold Ap at *
    have e : (D : ℂ) * s0 + ((j * D : ℕ) : ℂ) - gz (sc.1 + ((j * D : ℕ) : ℤ), sc.2) =
        (D : ℂ) * s0 - gz sc := by
      simp only [gz]; push_cast; ring
    rw [e]; exact hs
  have h2 := h1.div hN
  unfold Ap at h2
  have hk := abs_div_sub_natDiv_le D (Nat.mul_pos hR hN)
  have hx : xlin D R N sc j =
      [gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N, (0, ((D / (R * N) : ℕ) : ℤ))] := rfl
  rw [hx]
  generalize D / (R * N) = k at hk ⊢
  generalize gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N = g0 at h2 ⊢
  have h3 : ‖(D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ))‖ ≤ 1 := by
    have e : (D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ)) =
        (((D : ℝ) / ((R * N : ℕ) : ℝ) - (k : ℝ) : ℝ) : ℂ) * I := by
      simp only [gz]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hk
  have e : (D : ℂ) * ((sv s0 R v + j) / (N : ℂ)) - gpev [g0, (0, (k : ℤ))] v =
      (((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) / (N : ℂ) - gz g0) +
        v * ((D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ))) := by
    simp only [gpev_cons, gpev_nil, sv]
    push_cast
    field_simp
    ring
  rw [e]
  calc _ ≤ ‖((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) / (N : ℂ) - gz g0‖ +
        ‖v * ((D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ)))‖ :=
        norm_add_le _ _
    _ ≤ ((es / N + 3 : ℕ) : ℝ) + 1 * 1 := by
        rw [norm_mul]
        exact add_le_add h2 (mul_le_mul hv h3 (norm_nonneg _) zero_le_one)
    _ = _ := by push_cast; ring

/-- The model of `D (s - 1)`. -/
theorem slin_sound {D R : ℕ} (hR : 0 < R) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) :
    TM [(sc.1 - (D : ℤ), sc.2), (0, ((D / R : ℕ) : ℤ))] (es + 1)
      (fun v => (D : ℂ) * (sv s0 R v - 1)) := by
  intro v hv
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  unfold Ap at hs
  have hk := abs_div_sub_natDiv_le D hR
  generalize D / R = k at hk ⊢
  have h3 : ‖(D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ))‖ ≤ 1 := by
    have e : (D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ)) =
        (((D : ℝ) / (R : ℝ) - (k : ℝ) : ℝ) : ℂ) * I := by
      simp only [gz]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hk
  have e : (D : ℂ) * (sv s0 R v - 1) -
        gpev [(sc.1 - (D : ℤ), sc.2), (0, (k : ℤ))] v =
      ((D : ℂ) * s0 - gz sc) + v * ((D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ))) := by
    simp only [gpev_cons, gpev_nil, sv, gz]
    push_cast
    field_simp
    ring
  rw [e]
  calc _ ≤ ‖(D : ℂ) * s0 - gz sc‖ +
        ‖v * ((D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ)))‖ := norm_add_le _ _
    _ ≤ (es : ℝ) + 1 * 1 := by
        rw [norm_mul]
        exact add_le_add hs (mul_le_mul hv h3 (norm_nonneg _) zero_le_one)
    _ = _ := by push_cast; ring

/-- Exact Bernoulli data: the list holds `B_m / m!` as fractions for `m = m₀, m₀ + 1, …`. -/
def BernList : ℕ → List (ℤ × ℕ) → Prop
  | _, [] => True
  | m, b :: bs =>
    0 < b.2 ∧ ((b.1 : ℂ) / (b.2 : ℂ) = ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ)) ∧
      BernList (m + 1) bs

/-- `∏_{i<j} (s + i) / N`. -/
noncomputable def xprod (s0 : ℂ) (R N j : ℕ) (v : ℂ) : ℂ :=
  ∏ i ∈ Finset.range j, ((sv s0 R v + i) / (N : ℂ))

/-- `∑_{2 ≤ m < j + 2} (B_m / m!) ∏_{i<m-1} (s + i) / N`. -/
noncomputable def gsum (s0 : ℂ) (R N j : ℕ) (v : ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico 2 (j + 2),
    ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * xprod s0 R N (m - 1) v

theorem xprod_succ (s0 : ℂ) (R N j : ℕ) (v : ℂ) :
    xprod s0 R N (j + 1) v = xprod s0 R N j v * ((sv s0 R v + j) / (N : ℂ)) := by
  unfold xprod; rw [Finset.prod_range_succ]

theorem gsum_succ (s0 : ℂ) (R N j : ℕ) (v : ℂ) :
    gsum s0 R N (j + 1) v = gsum s0 R N j v +
      ((bernoulli (j + 2) : ℚ) : ℂ) / ((j + 2).factorial : ℂ) * xprod s0 R N (j + 1) v := by
  unfold gsum
  rw [show j + 1 + 2 = (j + 2) + 1 from rfl, Finset.sum_Ico_succ_top (by omega : 2 ≤ j + 2)]
  rfl

/-- The products `P_j` and the partial sums `G_j` of the correction terms. -/
def emLoop (D R d N : ℕ) (sc : GI) (es : ℕ) :
    List (ℤ × ℕ) → ℕ → (List GI × ℕ) → (List GI × ℕ) → (List GI × ℕ) × (List GI × ℕ)
  | [], _, P, G => (P, G)
  | b :: bs, j, P, G =>
    emLoop D R d N sc es bs (j + 1) (tmul D d P (xlin D R N sc j, es / N + 4))
      (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4))))

theorem emLoop_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) (hN : 0 < N) {sc : GI} {es : ℕ}
    {s0 : ℂ} (hs : Ap sc es ((D : ℂ) * s0)) (bs : List (ℤ × ℕ)) :
    ∀ (j : ℕ) (P G : List GI × ℕ), BernList (j + 2) bs →
      TM P.1 P.2 (fun v => (D : ℂ) * xprod s0 R N j v) →
      TM G.1 G.2 (fun v => (D : ℂ) * gsum s0 R N j v) →
      TM (emLoop D R d N sc es bs j P G).1.1 (emLoop D R d N sc es bs j P G).1.2
          (fun v => (D : ℂ) * xprod s0 R N (j + bs.length) v) ∧
        TM (emLoop D R d N sc es bs j P G).2.1 (emLoop D R d N sc es bs j P G).2.2
          (fun v => (D : ℂ) * gsum s0 R N (j + bs.length) v) := by
  induction bs with
  | nil => intro j P G _ hP hG; exact ⟨by simpa [emLoop] using hP, by simpa [emLoop] using hG⟩
  | cons b bs ih =>
    intro j P G hb hP hG
    obtain ⟨hb1, hb2, hb3⟩ := hb
    have hP' : TM (tmul D d P (xlin D R N sc j, es / N + 4)).1
        (tmul D d P (xlin D R N sc j, es / N + 4)).2
        (fun v => (D : ℂ) * xprod s0 R N (j + 1) v) := by
      have := TM.mul hD d (a := P) (b := (xlin D R N sc j, es / N + 4)) hP (xlin_sound hR hN hs j)
      refine this.congr ?_
      intro v _; rw [xprod_succ]
    have hG' : TM (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4)))).1
        (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4)))).2
        (fun v => (D : ℂ) * gsum s0 R N (j + 1) v) := by
      split_ifs with hz
      · refine hG.congr ?_
        intro v _
        rw [gsum_succ, ← hb2, hz]; simp
      · have := TM.tadd hG (TM.scal (num := b.1) hb1 hP')
        refine this.congr ?_
        intro v _
        rw [gsum_succ, ← hb2]; ring
    have := ih (j + 1) _ _ hb3 hP' hG'
    have e : j + (b :: bs).length = j + 1 + bs.length := by
      rw [List.length_cons]; omega
    rw [e]
    exact this

/-- Distance of a product polynomial from the constant `D²`. -/
def invErr (D : ℕ) (pr : List GI) : ℕ :=
  match pr with
  | [] => D * D
  | h :: t => n1 (h.1 - ((D * D : ℕ) : ℤ), h.2) + l1 t

theorem invErr_sound (D : ℕ) (pr : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev pr v - ((D * D : ℕ) : ℂ)‖ ≤ (invErr D pr : ℝ) := by
  cases pr with
  | nil => simp [invErr]
  | cons h t =>
    have e : gpev (h :: t) v - ((D * D : ℕ) : ℂ) =
        gz (h.1 - ((D * D : ℕ) : ℤ), h.2) + v * gpev t v := by
      simp only [gpev_cons, gz]; push_cast; ring
    rw [e]
    simp only [invErr, Nat.cast_add]
    calc _ ≤ ‖gz (h.1 - ((D * D : ℕ) : ℤ), h.2)‖ + ‖v * gpev t v‖ := norm_add_le _ _
      _ ≤ (n1 (h.1 - ((D * D : ℕ) : ℤ), h.2) : ℝ) + 1 * (l1 t : ℝ) := by
          rw [norm_mul]
          exact add_le_add (norm_gz_le _)
            (mul_le_mul hv (norm_gpev_le t hv) (norm_nonneg _) zero_le_one)
      _ = _ := by ring

/-- A posteriori verification of a reciprocal: if `q · (D u) ≈ D²` then `q ≈ D / u`. -/
theorem inv_sound {D : ℕ} (hD : 0 < D) {q S : List GI} {e1 : ℕ} {u : ℂ → ℂ}
    (hS : TM S e1 (fun v => (D : ℂ) * u v))
    (hη : 2 * (invErr D (pmul q S) + l1 q * e1) ≤ D * D) :
    (∀ v : ℂ, ‖v‖ ≤ 1 → u v ≠ 0) ∧
      TM q (2 * l1 q * (invErr D (pmul q S) + l1 q * e1) / (D * D) + 1)
        (fun v => (D : ℂ) / u v) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨η, hηd⟩ : ∃ η, η = invErr D (pmul q S) + l1 q * e1 := ⟨_, rfl⟩
  rw [← hηd] at hη ⊢
  have hηr : 2 * (η : ℝ) ≤ (D : ℝ) * D := by exact_mod_cast hη
  have key : ∀ v : ℂ, ‖v‖ ≤ 1 →
      ‖gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)‖ ≤ (η : ℝ) := by
    intro v hv
    have e : gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ) =
        (gpev (pmul q S) v - ((D * D : ℕ) : ℂ)) + gpev q v * ((D : ℂ) * u v - gpev S v) := by
      rw [gpev_pmul]; ring
    rw [e, hηd]
    have k1 := invErr_sound D (pmul q S) hv
    have k2 : ‖gpev q v * ((D : ℂ) * u v - gpev S v)‖ ≤ (l1 q : ℝ) * e1 := by
      rw [norm_mul]
      exact mul_le_mul (norm_gpev_le q hv) (hS v hv) (norm_nonneg _) (Nat.cast_nonneg _)
    refine (norm_add_le _ _).trans ?_
    push_cast at k1 ⊢; linarith
  have hu : ∀ v : ℂ, ‖v‖ ≤ 1 → u v ≠ 0 := by
    intro v hv h0
    have := key v hv
    rw [h0, mul_zero, mul_zero, zero_sub, norm_neg, Complex.norm_natCast] at this
    push_cast at this
    nlinarith
  refine ⟨hu, ?_⟩
  intro v hv
  have hk := key v hv
  have hq := norm_gpev_le q hv
  have huv := hu v hv
  have hDu : (D : ℂ) * u v ≠ 0 := mul_ne_zero hDc huv
  -- lower bound for ‖D u‖
  have h1 : (D : ℝ) * D - η ≤ ‖gpev q v‖ * ‖(D : ℂ) * u v‖ := by
    have e : gpev q v * ((D : ℂ) * u v) =
        ((D * D : ℕ) : ℂ) + (gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)) := by ring
    have := norm_sub_norm_le ((D * D : ℕ) : ℂ)
      (-(gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)))
    rw [norm_neg, sub_neg_eq_add, ← e, Complex.norm_natCast, norm_mul] at this
    push_cast at this hk
    linarith
  have hpos : 0 < ‖(D : ℂ) * u v‖ := norm_pos_iff.mpr hDu
  have h2 : (D : ℝ) * D / 2 ≤ (l1 q : ℝ) * ‖(D : ℂ) * u v‖ := by
    have : ‖gpev q v‖ * ‖(D : ℂ) * u v‖ ≤ (l1 q : ℝ) * ‖(D : ℂ) * u v‖ :=
      mul_le_mul_of_nonneg_right hq hpos.le
    linarith
  have e3 : (D : ℂ) / u v - gpev q v =
      -(gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)) / ((D : ℂ) * u v) := by
    push_cast; field_simp; ring
  rw [e3, norm_div, norm_neg]
  have h4 : (η : ℝ) / ‖(D : ℂ) * u v‖ ≤ ((2 * l1 q * η : ℕ) : ℝ) / ((D * D : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    push_cast
    have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
    nlinarith
  have h5 := real_div_le_nat_div_succ (2 * l1 q * η) (Nat.mul_pos hD hD)
  calc _ ≤ (η : ℝ) / ‖(D : ℂ) * u v‖ := div_le_div_of_nonneg_right hk hpos.le
    _ ≤ _ := h4
    _ ≤ _ := by push_cast at h5 ⊢; linarith

/-! ### The remainder -/

theorem rem_bound {N M : ℕ} (hN : 1 ≤ N) (hM : 3 ≤ M) {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re)
    (hs1 : s ≠ 1) {bb : ℝ} (hbb : betaB M / (M.factorial : ℝ) ≤ bb) :
    ‖riemannZeta s - EMmain N M s‖ ≤
      ‖∏ j ∈ Finset.range M, ((s + j) / (N : ℂ))‖ * ‖(N : ℂ) ^ (-s)‖ * N * (bb / ((M : ℝ) - 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h := zeta_EM_bound hN (by omega : 1 ≤ M) (s := s) (by linarith) hs1
  have hfac : (0 : ℝ) < (M.factorial : ℝ) := by positivity
  have e1 : ‖∏ j ∈ Finset.range M, ((s + j) / (N : ℂ))‖ =
      (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M := by
    rw [norm_prod]
    simp only [norm_div, Complex.norm_natCast]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have e2 : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re]
  have e3 : (N : ℝ) ^ (1 - s.re - M) = (N : ℝ) ^ (-s.re) * N / (N : ℝ) ^ M := by
    rw [show 1 - s.re - (M : ℝ) = -s.re + 1 - M by ring, Real.rpow_sub hNr,
      Real.rpow_add hNr, Real.rpow_one, Real.rpow_natCast]
  have hX : 0 ≤ (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M * (N : ℝ) ^ (-s.re) * N := by
    have : 0 ≤ ∏ j ∈ Finset.range M, ‖s + j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hNr.le _
    positivity
  have hden : 0 < s.re + M - 1 := by linarith
  have hB : 0 ≤ betaB M / (M.factorial : ℝ) := div_nonneg (betaB_nonneg M) hfac.le
  have e4 : (∏ j ∈ Finset.range M, ‖s + j‖) / (M.factorial : ℝ) *
        (betaB M * ((N : ℝ) ^ (1 - s.re - M) / (s.re + M - 1))) =
      (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M * (N : ℝ) ^ (-s.re) * N *
        (betaB M / (M.factorial : ℝ) / (s.re + M - 1)) := by
    rw [e3]; field_simp
  rw [e4] at h
  rw [e1, e2]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hX)
  calc betaB M / (M.factorial : ℝ) / (s.re + M - 1)
      ≤ betaB M / (M.factorial : ℝ) / ((M : ℝ) - 2) :=
        div_le_div_of_nonneg_left hB (by linarith) (by linarith)
    _ ≤ bb / ((M : ℝ) - 2) := div_le_div_of_nonneg_right hbb (by linarith)

theorem EMmain_sv {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (s0 : ℂ) (R : ℕ) (v : ℂ) :
    EMmain N M (sv s0 R v) = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-(sv s0 R v)) +
      ((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v) * (N : ℂ) ^ (-(sv s0 R v)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold EMmain gsum
  rw [show M - 1 + 2 = M + 1 by omega]
  have hT : ∀ m ∈ Finset.Ico 2 (M + 1), Tterm N m (sv s0 R v) =
      ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * xprod s0 R N (m - 1) v *
        (N : ℂ) ^ (-(sv s0 R v)) := by
    intro m _
    unfold Tterm Ppoly xprod
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    field_simp
  rw [Finset.sum_congr rfl hT, ← Finset.sum_mul]
  ring

/-! ### The enclosure of zeta -/

def findP (N : ℕ) : List PE → Option PE
  | [] => none
  | q :: ps => if q.p = N then some q else findP N ps

theorem findP_sound {N : ℕ} {ps : List PE} {q : PE} (h : findP N ps = some q) :
    q ∈ ps ∧ q.p = N := by
  induction ps with
  | nil => simp [findP] at h
  | cons a ps ih =>
    unfold findP at h
    split_ifs at h with ha
    · have := Option.some.inj h
      subst this
      exact ⟨List.mem_cons_self, ha⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-- Assemble the enclosure from the partial sum `main` and the table entry `qN` of `N`. -/
def zetaFin (D R d N M bbn bbd : ℕ) (bs : List (ℤ × ℕ)) (q : List GI) (sc : GI)
    (main : List GI × ℕ × ℕ) (qN : PE) : Option (List GI × ℕ) :=
  let TN := termTM qN.L qN.eL (D * R) d qN.c qN.e
  let em := emLoop D R d N sc 2 bs 0 ([((D : ℤ), 0)], 0) ([], 0)
  let PM := tmul D d em.1 (xlin D R N sc (M - 1), 2 / N + 4)
  let η := invErr D (pmul q [(sc.1 - (D : ℤ), sc.2), (0, ((D / R : ℕ) : ℤ))]) + l1 q * (2 + 1)
  let H := tadd (tadd (q.map (gsmul (N : ℤ)), N * (2 * l1 q * η / (D * D) + 1))
    ([(((D / 2 : ℕ) : ℤ), 0)], 1)) em.2
  let tail := tmul D d H TN
  let rem := ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn) / (D * bbd * (M - 2)) + 1
  if 0 < D ∧ 0 < R ∧ 1 < N ∧ 3 ≤ M ∧ bs.length + 1 = M ∧ 0 < bbd ∧ main.2.2 = 2 ^ N - 1 ∧
      2 * (qN.L.natAbs + qN.eL) ≤ D * R * (d + 2) ∧ 2 * η ≤ D * D then
    some (padd main.1 tail.1, main.2.1 + tail.2 + rem)
  else none

theorem sv_re_ge {s0 : ℂ} (hs0 : s0.re = 1 / 2) {R : ℕ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    -(1 / 2 : ℝ) ≤ (sv s0 R v).re := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (sv s0 R v).re = s0.re - v.im / R := by
    unfold sv
    rw [Complex.add_re, Complex.div_natCast_re, Complex.I_mul_re]
    ring
  have h2 : |v.im| ≤ 1 := (Complex.abs_im_le_norm v).trans hv
  have h3 : v.im / R ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact (le_abs_self _).trans (h2.trans hRr)
  rw [h1, hs0]; linarith

theorem zetaFin_sound {D R d N M bbn bbd : ℕ} {bs : List (ℤ × ℕ)} {q : List GI} {sc : GI}
    {main : List GI × ℕ × ℕ} {qN : PE} {s0 : ℂ} {cs : List GI} {E : ℕ} (hs0 : s0.re = 1 / 2)
    (hsc : Ap sc 2 ((D : ℂ) * s0))
    (hmain : 0 < D → 0 < R → 1 < N → main.2.2 = 2 ^ N - 1 → TM main.1 main.2.1
      (fun v => ∑ n ∈ Finset.Ico 1 N, (D : ℂ) * (n : ℂ) ^ (-(sv s0 R v))))
    (hqN : PEvalid D s0 qN) (hqNp : qN.p = N) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : zetaFin D R d N M bbn bbd bs q sc main qN = some (cs, E)) :
    0 < D ∧ 0 < R ∧ (∀ v : ℂ, ‖v‖ ≤ 1 → sv s0 R v ≠ 1) ∧
      TM cs E (fun v => (D : ℂ) * riemannZeta (sv s0 R v)) := by
  unfold zetaFin at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨hD, hR, hN, hM, hlen, hbbd, hmask, hcond, hη⟩ := hc
  have hres := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hcs, hE⟩ := hres
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨hq1, hq2, hq3⟩ := hqN
  rw [hqNp] at hq2 hq3
  -- the term N^(-s)
  obtain ⟨TN, hTN⟩ : ∃ TN, TN = termTM qN.L qN.eL (D * R) d qN.c qN.e := ⟨_, rfl⟩
  have tTN : TM TN.1 TN.2 (fun v => (D : ℂ) * (N : ℂ) ^ (-(sv s0 R v))) := by
    rw [hTN]
    refine (termTM_sound hD hR hq3 d hcond hq2).congr ?_
    intro v _
    rw [cpow_sv (by omega : 1 ≤ N)]; ring
  -- the Euler–Maclaurin products
  obtain ⟨em, hem⟩ : ∃ em, em = emLoop D R d N sc 2 bs 0 ([((D : ℤ), 0)], 0) ([], 0) :=
    ⟨_, rfl⟩
  have hP0 : TM ([((D : ℤ), 0)], 0).1 ([((D : ℤ), 0)], 0).2
      (fun v => (D : ℂ) * xprod s0 R N 0 v) := by
    intro v _; simp [xprod, gz]
  have hG0 : TM (([] : List GI), 0).1 (([] : List GI), 0).2
      (fun v => (D : ℂ) * gsum s0 R N 0 v) := by
    intro v _; simp [gsum]
  have hemS := emLoop_sound (d := d) hD hR hN0 hsc bs 0 _ _ hbs hP0 hG0
  rw [← hem, zero_add, show bs.length = M - 1 by omega] at hemS
  obtain ⟨tP, tG⟩ := hemS
  obtain ⟨PM, hPM⟩ : ∃ PM, PM = tmul D d em.1 (xlin D R N sc (M - 1), 2 / N + 4) := ⟨_, rfl⟩
  have tPM : TM PM.1 PM.2 (fun v => (D : ℂ) * xprod s0 R N M v) := by
    rw [hPM]
    have := TM.mul hD d (a := em.1) (b := (xlin D R N sc (M - 1), 2 / N + 4)) tP
      (xlin_sound hR hN0 hsc (M - 1))
    refine this.congr ?_
    intro v _
    rw [← xprod_succ, show M - 1 + 1 = M by omega]
  -- the reciprocal of s - 1
  have tS := slin_sound (D := D) hR hsc
  obtain ⟨hne, tinv⟩ := inv_sound hD tS hη
  obtain ⟨η, hηd⟩ : ∃ η, η = invErr D (pmul q [(sc.1 - (D : ℤ), sc.2),
      (0, ((D / R : ℕ) : ℤ))]) + l1 q * (2 + 1) := ⟨_, rfl⟩
  rw [← hηd] at tinv
  have hne1 : ∀ v : ℂ, ‖v‖ ≤ 1 → sv s0 R v ≠ 1 := fun v hv h1 => hne v hv (by rw [h1, sub_self])
  -- the factor H
  have thalf : TM [(((D / 2 : ℕ) : ℤ), 0)] 1 (fun _ => (D : ℂ) * (1 / 2)) := by
    refine TM.const ?_
    unfold Ap
    have hk := abs_div_sub_natDiv_le D (by norm_num : 0 < 2)
    generalize D / 2 = k at hk ⊢
    have e : (D : ℂ) * (1 / 2) - gz ((k : ℤ), 0) =
        (((D : ℝ) / ((2 : ℕ) : ℝ) - (k : ℝ) : ℝ) : ℂ) := by
      simp only [gz]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hk
  obtain ⟨H, hH⟩ : ∃ H, H = tadd (tadd (q.map (gsmul (N : ℤ)),
      N * (2 * l1 q * η / (D * D) + 1)) ([(((D / 2 : ℕ) : ℤ), 0)], 1)) em.2 := ⟨_, rfl⟩
  have tH : TM H.1 H.2 (fun v => (D : ℂ) *
      ((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v)) := by
    rw [hH]
    have t1 := TM.tadd (a := (q.map (gsmul (N : ℤ)), N * (2 * l1 q * η / (D * D) + 1)))
      (b := ([(((D / 2 : ℕ) : ℤ), 0)], 1)) (tinv.smulN N) thalf
    have t2 := TM.tadd t1 tG
    refine t2.congr ?_
    intro v _; ring
  obtain ⟨tail, htail⟩ : ∃ tail, tail = tmul D d H TN := ⟨_, rfl⟩
  have ttail : TM tail.1 tail.2 (fun v => (D : ℂ) *
      (((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v) *
        (N : ℂ) ^ (-(sv s0 R v)))) := by
    rw [htail]; exact TM.mul hD d tH tTN
  -- the main part
  have tmain := hmain hD hR hN hmask
  have tEM : TM (padd main.1 tail.1) (main.2.1 + tail.2)
      (fun v => (D : ℂ) * EMmain N M (sv s0 R v)) := by
    refine (TM.add tmain ttail).congr ?_
    intro v _
    rw [EMmain_sv (by omega) (by omega), mul_add, Finset.mul_sum]
  refine ⟨hD, hR, hne1, ?_⟩
  intro v hv
  have hrem := rem_bound (N := N) (M := M) (by omega) hM (sv_re_ge hs0 hR hv) (hne1 v hv) hbb
  have kP := tPM.norm_le hv
  have kN := tTN.norm_le hv
  rw [norm_mul, Complex.norm_natCast] at kP kN
  have hM2 : (0 : ℝ) < (M : ℝ) - 2 := by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hbbdr : (0 : ℝ) < bbd := by exact_mod_cast hbbd
  have hremN : (D : ℝ) * ‖riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)‖ ≤
      (((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn / (D * bbd * (M - 2)) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < D * bbd * (M - 2) := Nat.mul_pos (Nat.mul_pos hD hbbd) (by omega)
    have k := real_div_le_nat_div_succ ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn) hpos
    refine le_trans ?_ k
    have a1 : ‖xprod s0 R N M v‖ ≤ ((l1 PM.1 + PM.2 : ℕ) : ℝ) / D := by
      rw [le_div_iff₀ hDr]; linarith
    have a2 : ‖(N : ℂ) ^ (-(sv s0 R v))‖ ≤ ((l1 TN.1 + TN.2 : ℕ) : ℝ) / D := by
      rw [le_div_iff₀ hDr]; linarith
    have hbb0 : 0 ≤ (bbn : ℝ) / bbd / ((M : ℝ) - 2) := by positivity
    have step : ‖xprod s0 R N M v‖ * ‖(N : ℂ) ^ (-(sv s0 R v))‖ * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2)) ≤
        ((l1 PM.1 + PM.2 : ℕ) : ℝ) / D * (((l1 TN.1 + TN.2 : ℕ) : ℝ) / D) * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ hbb0
      refine mul_le_mul_of_nonneg_right ?_ hNr.le
      exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    have hcast : ((D * bbd * (M - 2) : ℕ) : ℝ) = (D : ℝ) * bbd * ((M : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ M)]; norm_num
    have hx : (D : ℝ) * ‖riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)‖ ≤
        (D : ℝ) * (((l1 PM.1 + PM.2 : ℕ) : ℝ) / D * (((l1 TN.1 + TN.2 : ℕ) : ℝ) / D) * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2))) :=
      mul_le_mul_of_nonneg_left ((hrem.trans_eq (by rfl)).trans step) hDr.le
    refine hx.trans (le_of_eq ?_)
    rw [hcast]
    push_cast
    field_simp
  have hfin := tEM v hv
  have hcs' : padd main.1 tail.1 = cs := by
    subst htail hH hηd hPM hem hTN; exact hcs
  have hE' : main.2.1 + tail.2 +
      ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn / (D * bbd * (M - 2)) + 1) = E := by
    subst htail hH hηd hPM hem hTN; exact hE
  rw [← hcs', ← hE']
  have e : (D : ℂ) * riemannZeta (sv s0 R v) - gpev (padd main.1 tail.1) v =
      (D : ℂ) * (riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)) +
        ((D : ℂ) * EMmain N M (sv s0 R v) - gpev (padd main.1 tail.1) v) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  push_cast at hfin hremN ⊢
  linarith

/-- The fixed-point centre of `D (1/2 + i Tn / Td)`. -/
def scOf (D Tn Td : ℕ) : GI := (((D / 2 : ℕ) : ℤ), ((Tn * D / Td : ℕ) : ℤ))

/-- The enclosure of `D ζ(s₀ + i v / R)` for `s₀ = 1/2 + i Tn / Td`. -/
def zetaTM (D R d N M Tn Td K ms fuel : ℕ) (logs : List (ℕ × ℤ × ℕ)) (bs : List (ℤ × ℕ))
    (bbn bbd : ℕ) (q : List GI) : Option (List GI × ℕ) :=
  (findP N (mkTable D K ms (scOf D Tn Td) 2 logs)).bind fun qN =>
    if 0 < Td ∧ 0 < K ∧ 0 < D then
      zetaFin D R d N M bbn bbd bs q (scOf D Tn Td)
        (mainSum D R d N fuel (mkTable D K ms (scOf D Tn Td) 2 logs)) qN
    else none

/-- The centre `1/2 + i Tn / Td` of a cell. -/
noncomputable def cellS0 (Tn Td : ℕ) : ℂ := 1 / 2 + I * ((Tn : ℂ) / (Td : ℂ))

theorem cellS0_re (Tn Td : ℕ) : (cellS0 Tn Td).re = 1 / 2 := by
  unfold cellS0
  rw [Complex.add_re, Complex.I_mul_re]
  have : ((Tn : ℂ) / (Td : ℂ)).im = 0 := by
    rw [Complex.div_natCast_im]; simp
  rw [this]; norm_num

theorem scOf_sound (D Tn : ℕ) {Td : ℕ} (hTd : 0 < Td) :
    Ap (scOf D Tn Td) 2 ((D : ℂ) * cellS0 Tn Td) := by
  unfold Ap cellS0 scOf
  have hk1 := abs_div_sub_natDiv_le D (by norm_num : 0 < 2)
  have hk2 := abs_div_sub_natDiv_le (Tn * D) hTd
  generalize D / 2 = k1 at hk1 ⊢
  generalize Tn * D / Td = k2 at hk2 ⊢
  have e : (D : ℂ) * (1 / 2 + I * ((Tn : ℂ) / (Td : ℂ))) - gz ((k1 : ℤ), (k2 : ℤ)) =
      (((D : ℝ) / ((2 : ℕ) : ℝ) - (k1 : ℝ) : ℝ) : ℂ) +
        ((((Tn * D : ℕ) : ℝ) / (Td : ℝ) - (k2 : ℝ) : ℝ) : ℂ) * I := by
    simp only [gz]; push_cast; ring
  rw [e]
  calc _ ≤ ‖(((D : ℝ) / ((2 : ℕ) : ℝ) - (k1 : ℝ) : ℝ) : ℂ)‖ +
        ‖((((Tn * D : ℕ) : ℝ) / (Td : ℝ) - (k2 : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add hk1 hk2
    _ = _ := by norm_num

theorem zetaTM_sound {D R d N M Tn Td K ms fuel : ℕ} {logs : List (ℕ × ℤ × ℕ)}
    {bs : List (ℤ × ℕ)} {bbn bbd : ℕ} {q : List GI} {cs : List GI} {E : ℕ}
    (hlogs : ∀ x ∈ logs, LogValid D x) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : zetaTM D R d N M Tn Td K ms fuel logs bs bbn bbd q = some (cs, E)) :
    0 < D ∧ 0 < R ∧ (∀ v : ℂ, ‖v‖ ≤ 1 → sv (cellS0 Tn Td) R v ≠ 1) ∧
      TM cs E (fun v => (D : ℂ) * riemannZeta (sv (cellS0 Tn Td) R v)) := by
  unfold zetaTM at h
  obtain ⟨qN, hqN, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  obtain ⟨hTd, hK, hD⟩ := hc
  have hsc := scOf_sound D Tn hTd
  have htab := mkTable_sound (ms := ms) hD hK hsc logs hlogs
  obtain ⟨hmem, hp⟩ := findP_sound hqN
  refine zetaFin_sound (cellS0_re Tn Td) hsc ?_ (htab qN hmem) hp hbs hbb h
  intro hD' hR' hN' hmask
  exact mainSum_sound hD' hR' hN' htab hmask

end MertensDisproof
