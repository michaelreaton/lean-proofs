import LatinImbalance.LatinImbalanceBasic
import LatinImbalance.LatinImbalanceArith

/-!
# Latin rectangles: the two-block modular construction

Split the `k = a + b` rows into a block of `a` rows and a block of `b` rows. The core symbols are
the tuples `(s_a, c_a, s_b, c_b, t₀, v) ∈ [a]² × [b]² × [k] × [q]`. Row `i = j < a` of the first
block puts a core symbol at the mixed-radix position (radices `a, a, b, b, k, q`) of
`(R_a((c_a + j s_a) mod a), s_a, s_b, c_b, (t₀ + i) mod k, v)`; row `i = a + j` of the second
block uses `(R_b((c_b + j s_b) mod b), s_b, s_a, c_a, (t₀ + i) mod k, v)` (radices
`b, b, a, a, k, q`). Here `R_m(z) = 2z` if `2z < m` and `2(m − z) − 1` otherwise is the folded
order. The low-order tag `(t₀ + i) mod k` makes the columns Latin. The remaining `r ≥ k` symbols
are placed cyclically in the last `r` columns.

`core_dist` is the pair estimate `|6 d(x, y) − 2 M k| ≤ 24 M + Q_a W_a + Q_b W_b`.
-/

namespace LatinImbalance

open Finset

/-- The folded order `R_m`. -/
def Rf (m z : ℕ) : ℕ := if 2 * z < m then 2 * z else 2 * (m - z) - 1

lemma Rf_lt {m z : ℕ} (hz : z < m) : Rf m z < m := by
  unfold Rf; split_ifs <;> omega

lemma Rf_inj {m z z' : ℕ} (hz : z < m) (hz' : z' < m) (h : Rf m z = Rf m z') : z = z' := by
  unfold Rf at h; split_ifs at h <;> omega

lemma Rf_Tm {m z : ℕ} (hz : z < m) :
    Tm m z - 1 ≤ (Rf m z : ℤ) ∧ (Rf m z : ℤ) ≤ Tm m z := by
  unfold Rf Tm
  by_cases h : 2 * z < m
  · have h' : 2 * (z : ℤ) < m := by exact_mod_cast h
    simp only [h, h', ite_true]; push_cast; omega
  · have h' : ¬ 2 * (z : ℤ) < m := by exact_mod_cast h
    simp only [h, h', ite_false]
    have : 1 ≤ 2 * (m - z) := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_sub hz.le]
    push_cast; omega

/-! ### Mixed radix -/

lemma mr_eq {q X X' d d' : ℕ} (hd : d < q) (hd' : d' < q) (h : X * q + d = X' * q + d') :
    X = X' ∧ d = d' := by
  rcases lt_trichotomy X X' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    linarith
  · subst heq; exact ⟨rfl, by omega⟩
  · exfalso
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    linarith

lemma mr_lt {q X A d : ℕ} (hX : X < A) (hd : d < q) : X * q + d < A * q := by
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hX)
  rw [Nat.succ_mul] at this
  linarith

/-- Mixed-radix encoding with radices `(m, m, l, l, k, q)`. -/
def enc (k q m l d0 d1 d2 d3 d4 d5 : ℕ) : ℕ :=
  ((((d0 * m + d1) * l + d2) * l + d3) * k + d4) * q + d5

/-- The low part of the encoding. -/
def lowEnc (k q l d1 d2 d3 d4 d5 : ℕ) : ℕ := (((d1 * l + d2) * l + d3) * k + d4) * q + d5

lemma enc_split (k q m l d0 d1 d2 d3 d4 d5 : ℕ) :
    enc k q m l d0 d1 d2 d3 d4 d5 = (m * l * l * k * q) * d0 + lowEnc k q l d1 d2 d3 d4 d5 := by
  unfold enc lowEnc; ring

lemma lowEnc_lt {k q m l d1 d2 d3 d4 d5 : ℕ} (h1 : d1 < m) (h2 : d2 < l) (h3 : d3 < l)
    (h4 : d4 < k) (h5 : d5 < q) : lowEnc k q l d1 d2 d3 d4 d5 < m * l * l * k * q := by
  unfold lowEnc
  exact mr_lt (mr_lt (mr_lt (mr_lt h1 h2) h3) h4) h5

lemma enc_lt {k q m l d0 d1 d2 d3 d4 d5 : ℕ} (h0 : d0 < m) (h1 : d1 < m) (h2 : d2 < l)
    (h3 : d3 < l) (h4 : d4 < k) (h5 : d5 < q) :
    enc k q m l d0 d1 d2 d3 d4 d5 < m * m * l * l * k * q := by
  unfold enc
  exact mr_lt (mr_lt (mr_lt (mr_lt (mr_lt h0 h1) h2) h3) h4) h5

lemma enc_inj {k q m l d0 d1 d2 d3 d4 d5 e0 e1 e2 e3 e4 e5 : ℕ}
    (h1 : d1 < m) (h2 : d2 < l) (h3 : d3 < l) (h4 : d4 < k) (h5 : d5 < q)
    (h1' : e1 < m) (h2' : e2 < l) (h3' : e3 < l) (h4' : e4 < k) (h5' : e5 < q)
    (h : enc k q m l d0 d1 d2 d3 d4 d5 = enc k q m l e0 e1 e2 e3 e4 e5) :
    d0 = e0 ∧ d1 = e1 ∧ d2 = e2 ∧ d3 = e3 ∧ d4 = e4 ∧ d5 = e5 := by
  unfold enc at h
  obtain ⟨g4, r5⟩ := mr_eq h5 h5' h
  obtain ⟨g3, r4⟩ := mr_eq h4 h4' g4
  obtain ⟨g2, r3⟩ := mr_eq h3 h3' g3
  obtain ⟨g1, r2⟩ := mr_eq h2 h2' g2
  obtain ⟨g0, r1⟩ := mr_eq h1 h1' g1
  exact ⟨g0, r1, r2, r3, r4, r5⟩

lemma enc_tag {k q m l m' l' d0 d1 d2 d3 d4 d5 e0 e1 e2 e3 e4 e5 : ℕ}
    (h4 : d4 < k) (h5 : d5 < q) (h4' : e4 < k) (h5' : e5 < q)
    (h : enc k q m l d0 d1 d2 d3 d4 d5 = enc k q m' l' e0 e1 e2 e3 e4 e5) : d4 = e4 := by
  unfold enc at h
  obtain ⟨g4, -⟩ := mr_eq h5 h5' h
  exact (mr_eq h4 h4' g4).2

/-! ### The parameters and the positions -/

/-- Parameters of the construction. -/
structure Params where
  a : ℕ
  b : ℕ
  k : ℕ
  q : ℕ
  r : ℕ
  ha : 0 < a
  hb : 0 < b
  hk : a + b = k
  hq : 0 < q
  hr : k ≤ r

namespace Params

variable (P : Params)

/-- The core symbols `(s_a, c_a, s_b, c_b, t₀, v)`. -/
abbrev Core := Fin P.a × Fin P.a × Fin P.b × Fin P.b × Fin P.k × Fin P.q

/-- Number of core symbols. -/
def M : ℕ := P.a * (P.a * (P.b * (P.b * (P.k * P.q))))

/-- Width of the rectangle. -/
def n : ℕ := P.M + P.r

/-- Scale of the first block: `M = a Q_a`. -/
def Qa : ℕ := P.a * P.b * P.b * P.k * P.q

/-- Scale of the second block: `M = b Q_b`. -/
def Qb : ℕ := P.b * P.a * P.a * P.k * P.q

lemma M_eq_a : P.M = P.a * P.Qa := by unfold M Qa; ring
lemma M_eq_b : P.M = P.b * P.Qb := by unfold M Qb; ring

lemma hkpos : 0 < P.k := by have := P.hk; have := P.ha; omega

/-- Column of core symbol `x` in row `i`. -/
def posCore (i : ℕ) (x : P.Core) : ℕ :=
  if i < P.a then
    enc P.k P.q P.a P.b (Rf P.a ((x.2.1.val + i * x.1.val) % P.a)) x.1.val x.2.2.1.val
      x.2.2.2.1.val ((x.2.2.2.2.1.val + i) % P.k) x.2.2.2.2.2.val
  else
    enc P.k P.q P.b P.a (Rf P.b ((x.2.2.2.1.val + (i - P.a) * x.2.2.1.val) % P.b)) x.2.2.1.val
      x.1.val x.2.1.val ((x.2.2.2.2.1.val + i) % P.k) x.2.2.2.2.2.val

lemma posCore_lt (i : ℕ) (x : P.Core) : P.posCore i x < P.M := by
  unfold posCore
  split_ifs
  · have := enc_lt (k := P.k) (q := P.q) (Rf_lt (Nat.mod_lt (x.2.1.val + i * x.1.val) P.ha))
      x.1.isLt x.2.2.1.isLt x.2.2.2.1.isLt (Nat.mod_lt (x.2.2.2.2.1.val + i) P.hkpos)
      x.2.2.2.2.2.isLt
    calc _ < _ := this
      _ = P.M := by unfold M; ring
  · have := enc_lt (k := P.k) (q := P.q)
      (Rf_lt (Nat.mod_lt (x.2.2.2.1.val + (i - P.a) * x.2.2.1.val) P.hb))
      x.2.2.1.isLt x.1.isLt x.2.1.isLt (Nat.mod_lt (x.2.2.2.2.1.val + i) P.hkpos) x.2.2.2.2.2.isLt
    calc _ < _ := this
      _ = P.M := by unfold M; ring

lemma mod_cancel {m c c' t : ℕ} (hc : c < m) (hc' : c' < m) (h : (c + t) % m = (c' + t) % m) :
    c = c' := by
  have h' : c % m = c' % m := Nat.ModEq.add_right_cancel' t h
  rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h'

lemma posCore_inj (i : ℕ) : Function.Injective (P.posCore i) := by
  rintro ⟨x1, x2, x3, x4, x5, x6⟩ ⟨y1, y2, y3, y4, y5, y6⟩ h
  unfold posCore at h
  simp only at h
  split_ifs at h with hi
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := enc_inj x1.isLt x3.isLt x4.isLt (Nat.mod_lt _ P.hkpos)
      x6.isLt y1.isLt y3.isLt y4.isLt (Nat.mod_lt _ P.hkpos) y6.isLt h
    have z := Rf_inj (Nat.mod_lt _ P.ha) (Nat.mod_lt _ P.ha) e0
    rw [e1] at z
    have e2' := mod_cancel x2.isLt y2.isLt z
    have e4' := mod_cancel x5.isLt y5.isLt e4
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact ⟨e1, e2', e2, e3, e4', e5⟩
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := enc_inj x3.isLt x1.isLt x2.isLt (Nat.mod_lt _ P.hkpos)
      x6.isLt y3.isLt y1.isLt y2.isLt (Nat.mod_lt _ P.hkpos) y6.isLt h
    have z := Rf_inj (Nat.mod_lt _ P.hb) (Nat.mod_lt _ P.hb) e0
    rw [e1] at z
    have e4'' := mod_cancel x4.isLt y4.isLt z
    have e4' := mod_cancel x5.isLt y5.isLt e4
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact ⟨e2, e3, e1, e4'', e4', e5⟩

lemma posCore_tag (i : ℕ) (x : P.Core) :
    ∃ m l d0 d1 d2 d3, P.posCore i x =
      enc P.k P.q m l d0 d1 d2 d3 ((x.2.2.2.2.1.val + i) % P.k) x.2.2.2.2.2.val := by
  unfold posCore
  split_ifs
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, rfl⟩

lemma posCore_col (x : P.Core) {i i' : ℕ} (hi : i < P.k) (hi' : i' < P.k)
    (h : P.posCore i x = P.posCore i' x) : i = i' := by
  obtain ⟨m, l, d0, d1, d2, d3, h1⟩ := P.posCore_tag i x
  obtain ⟨m', l', e0, e1, e2, e3, h2⟩ := P.posCore_tag i' x
  rw [h1, h2] at h
  have t := enc_tag (Nat.mod_lt _ P.hkpos) x.2.2.2.2.2.isLt (Nat.mod_lt _ P.hkpos)
    x.2.2.2.2.2.isLt h
  have t' : i % P.k = i' % P.k := Nat.ModEq.add_left_cancel' _ t
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at t'

/-- Column of a symbol in row `i`. -/
def pos (i : Fin P.k) : P.Core ⊕ Fin P.r → ℕ :=
  Sum.elim (P.posCore i.val) (fun u => P.M + (u.val + i.val) % P.r)

/-- The construction as a rectangle on the symbol type `Core ⊕ Fin r`. -/
def rect : PosRect P.k P.n (P.Core ⊕ Fin P.r) where
  pos := P.pos
  lt i x := by
    have hr : 0 < P.r := lt_of_lt_of_le P.hkpos P.hr
    cases x with
    | inl x => have := P.posCore_lt i x; unfold n; simp only [pos, Sum.elim_inl]; omega
    | inr u => have := Nat.mod_lt (u.val + i.val) hr; unfold n; simp only [pos, Sum.elim_inr]; omega
  inj i := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => simp only [pos, Sum.elim_inl] at h; rw [P.posCore_inj i h]
      | inr v =>
        have := P.posCore_lt i x
        simp only [pos, Sum.elim_inl, Sum.elim_inr] at h; omega
    | inr u =>
      cases y with
      | inl y =>
        have := P.posCore_lt i y
        simp only [pos, Sum.elim_inl, Sum.elim_inr] at h; omega
      | inr v =>
        simp only [pos, Sum.elim_inr] at h
        have h' : (u.val + i.val) % P.r = (v.val + i.val) % P.r := by omega
        exact congrArg Sum.inr (Fin.ext (mod_cancel u.isLt v.isLt h'))
  col_inj x := by
    intro i i' h
    cases x with
    | inl x =>
      simp only [pos, Sum.elim_inl] at h
      exact Fin.ext (P.posCore_col x i.isLt i'.isLt h)
    | inr u =>
      simp only [pos, Sum.elim_inr] at h
      have h' : (u.val + i.val) % P.r = (u.val + i'.val) % P.r := by omega
      have h'' : i.val % P.r = i'.val % P.r := Nat.ModEq.add_left_cancel' _ h'
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt P.hr),
        Nat.mod_eq_of_lt (lt_of_lt_of_le i'.isLt P.hr)] at h''
      exact Fin.ext h''

lemma card_symbols : Fintype.card (P.Core ⊕ Fin P.r) = P.n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, n, M]

/-! ### The distance of two core symbols -/

/-- Rounding: positions `Q R + lo` versus the ideal `Q T`. -/
lemma round_estimate (Q R R' T T' lo lo' : ℤ) (hQ : 0 < Q) (hR : T - 1 ≤ R ∧ R ≤ T)
    (hR' : T' - 1 ≤ R' ∧ R' ≤ T') (hlo : 0 ≤ lo ∧ lo < Q) (hlo' : 0 ≤ lo' ∧ lo' < Q) :
    |(|(Q * R + lo) - (Q * R' + lo')| - Q * |T - T'|)| ≤ 2 * Q := by
  have hQT : Q * |T - T'| = |Q * (T - T')| := by rw [abs_mul, abs_of_pos hQ]
  rw [hQT]
  refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
  have e : Q * R + lo - (Q * R' + lo') - Q * (T - T') =
      (Q * (R - T) + lo) - (Q * (R' - T') + lo') := by ring
  rw [e, abs_le]
  constructor <;> nlinarith [hR.1, hR.2, hR'.1, hR'.2, hlo.1, hlo.2, hlo'.1, hlo'.2]

/-- One block: `|6 S − 2 Q m²| ≤ 12 Q m + Q W`. -/
theorem block_sum (m Q : ℕ) (hm : 0 < m) (hQ : 0 < Q) (c s c' s' : ℕ) (lo lo' : ℕ → ℕ)
    (hlo : ∀ j, lo j < Q) (hlo' : ∀ j, lo' j < Q) :
    |6 * ∑ j ∈ range m, |((Q * Rf m ((c + j * s) % m) + lo j : ℕ) : ℤ) -
        ((Q * Rf m ((c' + j * s') % m) + lo' j : ℕ) : ℤ)| - 2 * (Q : ℤ) * (m : ℤ) ^ 2|
      ≤ 12 * (Q : ℤ) * m + Q * Wt m s s' := by
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  set D := ∑ j ∈ range m, |Tm m (((c : ℤ) + j * s) % m) - Tm m (((c' : ℤ) + j * s') % m)|
  have hcast : ∀ c s j : ℕ, (((c + j * s) % m : ℕ) : ℤ) = ((c : ℤ) + j * s) % m := by
    intro c s j; push_cast; rfl
  set S := ∑ j ∈ range m, |((Q * Rf m ((c + j * s) % m) + lo j : ℕ) : ℤ) -
        ((Q * Rf m ((c' + j * s') % m) + lo' j : ℕ) : ℤ)|
  have hS : |S - Q * D| ≤ 2 * Q * m := by
    have e : S - Q * D = ∑ j ∈ range m,
        (|((Q * Rf m ((c + j * s) % m) + lo j : ℕ) : ℤ) - ((Q * Rf m ((c' + j * s') % m) + lo' j : ℕ) : ℤ)|
          - Q * |Tm m (((c : ℤ) + j * s) % m) - Tm m (((c' : ℤ) + j * s') % m)|) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ j ∈ range m,
        |(|((Q * Rf m ((c + j * s) % m) + lo j : ℕ) : ℤ) - ((Q * Rf m ((c' + j * s') % m) + lo' j : ℕ) : ℤ)|
          - Q * |Tm m (((c : ℤ) + j * s) % m) - Tm m (((c' : ℤ) + j * s') % m)|)| ≤ 2 * Q := by
      intro j _
      have r1 := Rf_Tm (Nat.mod_lt (c + j * s) hm)
      have r2 := Rf_Tm (Nat.mod_lt (c' + j * s') hm)
      rw [hcast] at r1 r2
      push_cast
      exact round_estimate (Q : ℤ) _ _ _ _ (lo j) (lo' j) hQz r1 r2
        ⟨by positivity, by exact_mod_cast hlo j⟩ ⟨by positivity, by exact_mod_cast hlo' j⟩
    refine le_trans (Finset.sum_le_sum this) ?_
    simp only [Finset.sum_const, card_range, nsmul_eq_mul]
    nlinarith
  have hB := block_estimate m hm (c : ℤ) (s : ℤ) (c' : ℤ) (s' : ℤ)
  have hB' : |6 * D - 2 * (m : ℤ) ^ 2| ≤ Wt m s s' := by
    have e : 6 * (m : ℤ) * D - 2 * (m : ℤ) ^ 3 = m * (6 * D - 2 * (m : ℤ) ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos hmz] at hB
    exact le_of_mul_le_mul_left hB hmz
  have e : 6 * S - 2 * (Q : ℤ) * (m : ℤ) ^ 2 = 6 * (S - Q * D) + Q * (6 * D - 2 * (m : ℤ) ^ 2) := by
    ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos hQz, abs_of_pos (by norm_num : (0 : ℤ) < 6)]
  nlinarith [mul_le_mul_of_nonneg_left hB' hQz.le]

/-- The integer distance of two core symbols. -/
def dZ (x y : P.Core) : ℤ := ∑ i ∈ range P.k, |(P.posCore i x : ℤ) - P.posCore i y|

/-- The pair estimate for core symbols. -/
theorem core_dist (x y : P.Core) :
    |6 * P.dZ x y - 2 * (P.M : ℤ) * P.k| ≤
      24 * (P.M : ℤ) + P.Qa * Wt P.a x.1.val y.1.val + P.Qb * Wt P.b x.2.2.1.val y.2.2.1.val := by
  have hQa : 0 < P.Qa := by unfold Qa; have := P.ha; have := P.hb; have := P.hkpos; have := P.hq; positivity
  have hQb : 0 < P.Qb := by unfold Qb; have := P.ha; have := P.hb; have := P.hkpos; have := P.hq; positivity
  -- split the rows into the two blocks
  have hsplit : P.dZ x y = ∑ j ∈ range P.a, |(P.posCore j x : ℤ) - P.posCore j y| +
      ∑ j ∈ range P.b, |(P.posCore (P.a + j) x : ℤ) - P.posCore (P.a + j) y| := by
    unfold dZ; rw [← P.hk, Finset.sum_range_add]
  -- first block
  have hA := block_sum P.a P.Qa P.ha hQa x.2.1.val x.1.val y.2.1.val y.1.val
    (fun j => lowEnc P.k P.q P.b x.1.val x.2.2.1.val x.2.2.2.1.val ((x.2.2.2.2.1.val + j) % P.k)
      x.2.2.2.2.2.val)
    (fun j => lowEnc P.k P.q P.b y.1.val y.2.2.1.val y.2.2.2.1.val ((y.2.2.2.2.1.val + j) % P.k)
      y.2.2.2.2.2.val)
    (fun j => by
      have := lowEnc_lt (k := P.k) (q := P.q) x.1.isLt x.2.2.1.isLt x.2.2.2.1.isLt
        (Nat.mod_lt (x.2.2.2.2.1.val + j) P.hkpos) x.2.2.2.2.2.isLt
      unfold Qa; exact this)
    (fun j => by
      have := lowEnc_lt (k := P.k) (q := P.q) y.1.isLt y.2.2.1.isLt y.2.2.2.1.isLt
        (Nat.mod_lt (y.2.2.2.2.1.val + j) P.hkpos) y.2.2.2.2.2.isLt
      unfold Qa; exact this)
  have eA : ∑ j ∈ range P.a, |(P.posCore j x : ℤ) - P.posCore j y| =
      ∑ j ∈ range P.a, |((P.Qa * Rf P.a ((x.2.1.val + j * x.1.val) % P.a) +
          lowEnc P.k P.q P.b x.1.val x.2.2.1.val x.2.2.2.1.val ((x.2.2.2.2.1.val + j) % P.k)
            x.2.2.2.2.2.val : ℕ) : ℤ) -
        ((P.Qa * Rf P.a ((y.2.1.val + j * y.1.val) % P.a) +
          lowEnc P.k P.q P.b y.1.val y.2.2.1.val y.2.2.2.1.val ((y.2.2.2.2.1.val + j) % P.k)
            y.2.2.2.2.2.val : ℕ) : ℤ)| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < P.a := mem_range.mp hj
    unfold posCore
    simp only [hj', ite_true, enc_split]
    rfl
  -- second block
  have hB := block_sum P.b P.Qb P.hb hQb x.2.2.2.1.val x.2.2.1.val y.2.2.2.1.val y.2.2.1.val
    (fun j => lowEnc P.k P.q P.a x.2.2.1.val x.1.val x.2.1.val ((x.2.2.2.2.1.val + (P.a + j)) % P.k)
      x.2.2.2.2.2.val)
    (fun j => lowEnc P.k P.q P.a y.2.2.1.val y.1.val y.2.1.val ((y.2.2.2.2.1.val + (P.a + j)) % P.k)
      y.2.2.2.2.2.val)
    (fun j => by
      have := lowEnc_lt (k := P.k) (q := P.q) x.2.2.1.isLt x.1.isLt x.2.1.isLt
        (Nat.mod_lt (x.2.2.2.2.1.val + (P.a + j)) P.hkpos) x.2.2.2.2.2.isLt
      unfold Qb; exact this)
    (fun j => by
      have := lowEnc_lt (k := P.k) (q := P.q) y.2.2.1.isLt y.1.isLt y.2.1.isLt
        (Nat.mod_lt (y.2.2.2.2.1.val + (P.a + j)) P.hkpos) y.2.2.2.2.2.isLt
      unfold Qb; exact this)
  have eB : ∑ j ∈ range P.b, |(P.posCore (P.a + j) x : ℤ) - P.posCore (P.a + j) y| =
      ∑ j ∈ range P.b, |((P.Qb * Rf P.b ((x.2.2.2.1.val + j * x.2.2.1.val) % P.b) +
          lowEnc P.k P.q P.a x.2.2.1.val x.1.val x.2.1.val ((x.2.2.2.2.1.val + (P.a + j)) % P.k)
            x.2.2.2.2.2.val : ℕ) : ℤ) -
        ((P.Qb * Rf P.b ((y.2.2.2.1.val + j * y.2.2.1.val) % P.b) +
          lowEnc P.k P.q P.a y.2.2.1.val y.1.val y.2.1.val ((y.2.2.2.2.1.val + (P.a + j)) % P.k)
            y.2.2.2.2.2.val : ℕ) : ℤ)| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj' : ¬ (P.a + j < P.a) := by omega
    unfold posCore
    simp only [hj', ite_false, enc_split, Nat.add_sub_cancel_left]
    rfl
  rw [hsplit, eA, eB]
  have hMa : (P.M : ℤ) = P.a * P.Qa := by exact_mod_cast P.M_eq_a
  have hMb : (P.M : ℤ) = P.b * P.Qb := by exact_mod_cast P.M_eq_b
  have hk : (P.k : ℤ) = P.a + P.b := by exact_mod_cast P.hk.symm
  set SA := ∑ j ∈ range P.a, |((P.Qa * Rf P.a ((x.2.1.val + j * x.1.val) % P.a) +
          lowEnc P.k P.q P.b x.1.val x.2.2.1.val x.2.2.2.1.val ((x.2.2.2.2.1.val + j) % P.k)
            x.2.2.2.2.2.val : ℕ) : ℤ) -
        ((P.Qa * Rf P.a ((y.2.1.val + j * y.1.val) % P.a) +
          lowEnc P.k P.q P.b y.1.val y.2.2.1.val y.2.2.2.1.val ((y.2.2.2.2.1.val + j) % P.k)
            y.2.2.2.2.2.val : ℕ) : ℤ)|
  set SB := ∑ j ∈ range P.b, |((P.Qb * Rf P.b ((x.2.2.2.1.val + j * x.2.2.1.val) % P.b) +
          lowEnc P.k P.q P.a x.2.2.1.val x.1.val x.2.1.val ((x.2.2.2.2.1.val + (P.a + j)) % P.k)
            x.2.2.2.2.2.val : ℕ) : ℤ) -
        ((P.Qb * Rf P.b ((y.2.2.2.1.val + j * y.2.2.1.val) % P.b) +
          lowEnc P.k P.q P.a y.2.2.1.val y.1.val y.2.1.val ((y.2.2.2.2.1.val + (P.a + j)) % P.k)
            y.2.2.2.2.2.val : ℕ) : ℤ)|
  have e : 6 * (SA + SB) - 2 * (P.M : ℤ) * P.k =
      (6 * SA - 2 * (P.Qa : ℤ) * (P.a : ℤ) ^ 2) + (6 * SB - 2 * (P.Qb : ℤ) * (P.b : ℤ) ^ 2) := by
    rw [hk]
    have h1 : 2 * (P.M : ℤ) * (P.a + P.b) = 2 * P.M * P.a + 2 * P.M * P.b := by ring
    rw [h1]
    nth_rewrite 1 [hMa]; rw [hMb]; ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  have : 12 * (P.Qa : ℤ) * P.a + 12 * (P.Qb : ℤ) * P.b = 24 * (P.M : ℤ) := by
    rw [show (24 : ℤ) * P.M = 12 * P.M + 12 * P.M by ring]
    nth_rewrite 1 [hMa]; rw [hMb]; ring
  linarith [hA, hB]

end Params

end LatinImbalance
