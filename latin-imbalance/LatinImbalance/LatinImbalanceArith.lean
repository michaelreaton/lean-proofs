import Mathlib

/-!
# Latin rectangles: the modular arithmetic behind the upper construction

For a modulus `m > 0` and residues `z ∈ [0, m)` put `P(z) = z (m − z)` and
`T(z) = 2 min(z, m − z)` (a folded "tent").

* `fold_identity`: `m |T x − T y| = 2 P(x + y) + 2 P(x − y) − P(2x) − P(2y)` (arguments mod `m`);
* `ap_sum`: `6 ∑_{j<m} P(c + j s) = m³ + m (6u(g − u) − g²)` with `g = gcd(s, m)`,
  `u = c mod g`, so the error is at most `m g²`;
* `block_estimate`: for one block of `m` rows the folded distances sum to `m²/3` up to an error
  controlled by four gcds;
* `sum_Wt_le`: averaging those gcds over the slopes, and `exists_split`: every `k ≥ 2` splits as
  `a + b` with `Φ a + Φ b ≤ 4`, where `Φ m = ∑_{t<m} gcd(t, m)² / m²`.
-/

namespace LatinImbalance

open Finset

/-- `P(z) = z (m − z)`. -/
def Pm (m z : ℤ) : ℤ := z * (m - z)

/-- The folded tent `T(z) = 2 min(z, m − z)`, written with the split `2z < m`. -/
def Tm (m z : ℤ) : ℤ := if 2 * z < m then 2 * z else 2 * (m - z)

lemma emod_of_lt_two (m z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 * m) :
    z % m = if z < m then z else z - m := by
  split_ifs with h
  · exact Int.emod_eq_of_lt h0 h
  · have e := Int.add_mul_emod_self_left (z - m) m 1
    rw [show z - m + m * 1 = z by ring] at e
    rw [e]
    exact Int.emod_eq_of_lt (by omega) (by omega)

lemma emod_of_sub (m x y : ℤ) (hx0 : 0 ≤ x) (hxm : x < m) (hy0 : 0 ≤ y) (hym : y < m) :
    (x - y) % m = if y ≤ x then x - y else x - y + m := by
  split_ifs with h
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have e := Int.add_mul_emod_self_left (x - y + m) m (-1)
    rw [show x - y + m + m * (-1) = x - y by ring] at e
    rw [e]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The folding identity (B). -/
theorem fold_identity (m x y : ℤ) (hx0 : 0 ≤ x) (hxm : x < m) (hy0 : 0 ≤ y) (hym : y < m) :
    m * |Tm m x - Tm m y| =
      2 * Pm m ((x + y) % m) + 2 * Pm m ((x - y) % m) - Pm m ((2 * x) % m) - Pm m ((2 * y) % m) := by
  rw [emod_of_lt_two m (x + y) (by omega) (by omega), emod_of_sub m x y hx0 hxm hy0 hym,
    emod_of_lt_two m (2 * x) (by omega) (by omega), emod_of_lt_two m (2 * y) (by omega) (by omega)]
  unfold Tm Pm
  rcases abs_cases ((if 2 * x < m then 2 * x else 2 * (m - x)) -
      (if 2 * y < m then 2 * y else 2 * (m - y))) with ⟨ha, hs⟩ | ⟨ha, hs⟩ <;>
    rw [ha] <;> split_ifs at hs ⊢ <;>
    first
    | omega
    | ring1
    | (obtain rfl : y = m - x := by omega
       ring1)
    | (obtain rfl : y = x := by omega
       ring1)

/-! ### Sums over arithmetic progressions -/

lemma periodic_iter (F : ℕ → ℤ) (L : ℕ) (hper : ∀ j, F (j + L) = F j) (g x : ℕ) :
    F (g * L + x) = F x := by
  induction g with
  | zero => simp
  | succ g ih => rw [show (g + 1) * L + x = (g * L + x) + L by ring, hper, ih]

lemma sum_periodic (F : ℕ → ℤ) (L : ℕ) (hper : ∀ j, F (j + L) = F j) (g : ℕ) :
    ∑ j ∈ range (g * L), F j = g * ∑ j ∈ range L, F j := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show (g + 1) * L = g * L + L by ring, Finset.sum_range_add, ih]
    simp_rw [periodic_iter F L hper g]
    push_cast; ring

/-- Closed form of `∑_{h<L} (u + g h)(A − u − g h)`. -/
lemma sum_quad (A u g : ℤ) (L : ℕ) :
    6 * ∑ h ∈ range L, (u + g * h) * (A - (u + g * h)) =
      6 * L * u * (A - u) + 3 * g * L * (L - 1) * (A - 2 * u) - g ^ 2 * L * (L - 1) * (2 * L - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

lemma ediv_emod_decomp (c g : ℤ) : c = c % g + g * (c / g) := by
  have := Int.emod_add_mul_ediv c g
  linarith

/-- (C): `6 ∑_{j<m} P((c + j s) mod m) = m³ + m (6u(g − u) − g²)`. -/
theorem ap_sum (m : ℕ) (hm : 0 < m) (c s : ℤ) :
    6 * ∑ j ∈ range m, Pm m ((c + j * s) % m) =
      (m : ℤ) ^ 3 + m * (6 * (c % (Int.gcd s m : ℤ)) * ((Int.gcd s m : ℤ) - c % (Int.gcd s m : ℤ))
        - (Int.gcd s m : ℤ) ^ 2) := by
  set g : ℕ := Int.gcd s m with hgdef
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right s hmz
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  obtain ⟨L, hL⟩ : (g : ℤ) ∣ m := Int.gcd_dvd_right s m
  obtain ⟨s₁, hs₁⟩ : (g : ℤ) ∣ s := Int.gcd_dvd_left s m
  have hLpos : 0 < L := by
    by_contra h; push Not at h; nlinarith [show (0 : ℤ) < m by exact_mod_cast hm]
  obtain ⟨Ln, rfl⟩ : ∃ Ln : ℕ, L = Ln := ⟨L.toNat, (Int.toNat_of_nonneg hLpos.le).symm⟩
  have hmn : m = g * Ln := by exact_mod_cast hL
  have hcop : IsCoprime s₁ (Ln : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := s) (j := m) (by omega)
    rw [← hgdef] at this
    rw [hs₁, hL, Int.mul_ediv_cancel_left _ hgz.ne', Int.mul_ediv_cancel_left _ hgz.ne'] at this
    exact this
  -- the summand is `Ln`-periodic in `j`
  let F : ℕ → ℤ := fun j => Pm m ((c + j * s) % m)
  have hper : ∀ j, F (j + Ln) = F j := by
    intro j
    simp only [F]
    congr 1
    have e : c + ((j + Ln : ℕ) : ℤ) * s = (c + j * s) + m * s₁ := by
      rw [hs₁, hL]; push_cast; ring
    rw [e, Int.add_mul_emod_self_left]
  have step1 : ∑ j ∈ range m, F j = g * ∑ j ∈ range Ln, F j := by
    rw [hmn]; exact_mod_cast sum_periodic F Ln hper g
  -- write the residues as `u + g h`
  set u := c % (g : ℤ) with hu
  set c₁ := c / (g : ℤ)
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hgz.ne'
  have hug : u < g := Int.emod_lt_of_pos _ hgz
  have hLz : (0 : ℤ) < Ln := hLpos
  have resid : ∀ j : ℕ, (c + j * s) % m = u + g * ((c₁ + j * s₁) % Ln) := by
    intro j
    have e1 : c + j * s = (u + g * ((c₁ + j * s₁) % Ln)) + m * ((c₁ + j * s₁) / Ln) := by
      have h1 : c = u + g * c₁ := ediv_emod_decomp c g
      have h2 := ediv_emod_decomp (c₁ + j * s₁) Ln
      rw [hL, hs₁]
      linear_combination h1 + (g : ℤ) * h2
    rw [e1, Int.add_mul_emod_self_left]
    have hr0 : 0 ≤ (c₁ + j * s₁) % Ln := Int.emod_nonneg _ hLz.ne'
    have hr1 : (c₁ + j * s₁) % Ln < Ln := Int.emod_lt_of_pos _ hLz
    apply Int.emod_eq_of_lt (by positivity)
    rw [hL]; nlinarith
  -- the residue map is a bijection of `range Ln`
  let φ : ℕ → ℕ := fun j => ((c₁ + j * s₁) % Ln).toNat
  have hφ : ∀ j, (φ j : ℤ) = (c₁ + j * s₁) % Ln := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hLz.ne')
  have φmem : ∀ j, φ j ∈ range Ln := by
    intro j; rw [mem_range]
    have := Int.emod_lt_of_pos (c₁ + j * s₁) hLz
    rw [← hφ] at this; exact_mod_cast this
  have φinj : Set.InjOn φ (range Ln : Set ℕ) := by
    intro j hj j' hj' h
    have hj := mem_range.mp hj; have hj' := mem_range.mp hj'
    have h2 : (c₁ + j * s₁) % Ln = (c₁ + j' * s₁) % Ln := by rw [← hφ, ← hφ, h]
    have hdvd : (Ln : ℤ) ∣ ((j : ℤ) - j') * s₁ := by
      have := Int.ModEq.dvd h2.symm
      rw [show c₁ + j * s₁ - (c₁ + j' * s₁) = ((j : ℤ) - j') * s₁ by ring] at this
      exact this
    have h3 : (Ln : ℤ) ∣ (j : ℤ) - j' := hcop.symm.dvd_of_dvd_mul_right hdvd
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
    omega
  have himage : (range Ln).image φ = range Ln := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨j, -, rfl⟩ := mem_image.mp hx; exact φmem j
    · rw [Finset.card_image_of_injOn φinj]
  have step2 : ∑ j ∈ range Ln, F j = ∑ h ∈ range Ln, Pm m (u + g * (h : ℤ)) := by
    rw [show ∑ h ∈ range Ln, Pm m (u + g * (h : ℤ)) =
        ∑ h ∈ (range Ln).image φ, Pm m (u + g * (h : ℤ)) by rw [himage], Finset.sum_image φinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, resid, hφ]
  rw [show ∑ j ∈ range m, Pm m ((c + j * s) % m) = ∑ j ∈ range m, F j from rfl, step1, step2]
  unfold Pm
  have := sum_quad (m : ℤ) u g Ln
  rw [mul_left_comm, this, hL]
  ring

lemma ap_error_bound (g u : ℤ) (h0 : 0 ≤ u) (h1 : u < g) :
    |6 * u * (g - u) - g ^ 2| ≤ g ^ 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g - 2 * u)]

/-- The error of a progression sum. -/
theorem ap_sum_error (m : ℕ) (hm : 0 < m) (c s : ℤ) :
    |6 * ∑ j ∈ range m, Pm m ((c + j * s) % m) - (m : ℤ) ^ 3| ≤ m * (Int.gcd s m : ℤ) ^ 2 := by
  rw [ap_sum m hm c s, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgz : (0 : ℤ) < (Int.gcd s m : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right s hmz
  exact mul_le_mul_of_nonneg_left
    (ap_error_bound _ _ (Int.emod_nonneg _ hgz.ne') (Int.emod_lt_of_pos _ hgz)) (by positivity)

/-! ### One block of rows -/

/-- The gcd weight of a pair of slopes. -/
def Wt (m : ℕ) (s s' : ℤ) : ℤ :=
  2 * (Int.gcd (s + s') m : ℤ) ^ 2 + 2 * (Int.gcd (s - s') m : ℤ) ^ 2 +
    (Int.gcd (2 * s) m : ℤ) ^ 2 + (Int.gcd (2 * s') m : ℤ) ^ 2

lemma emod_add_emod' (a b m : ℤ) : (a % m + b % m) % m = (a + b) % m := (Int.add_emod a b m).symm

lemma emod_sub_emod' (a b m : ℤ) : (a % m - b % m) % m = (a - b) % m := (Int.sub_emod a b m).symm

lemma emod_two_mul' (a m : ℤ) : (2 * (a % m)) % m = (2 * a) % m := by
  rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.mul_emod]

/-- (A), exact form: for one block of `m` rows with labels `(s, c)` and `(s', c')`,
`|6 m ∑_j |T(c + j s) − T(c' + j s')| − 2 m³| ≤ m W(s, s')`. -/
theorem block_estimate (m : ℕ) (hm : 0 < m) (c s c' s' : ℤ) :
    |6 * m * ∑ j ∈ range m, |Tm m ((c + j * s) % m) - Tm m ((c' + j * s') % m)| - 2 * (m : ℤ) ^ 3|
      ≤ m * Wt m s s' := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ j : ℕ, (m : ℤ) * |Tm m ((c + j * s) % m) - Tm m ((c' + j * s') % m)| =
      2 * Pm m ((c + c' + j * (s + s')) % m) + 2 * Pm m ((c - c' + j * (s - s')) % m)
        - Pm m ((2 * c + j * (2 * s)) % m) - Pm m ((2 * c' + j * (2 * s')) % m) := by
    intro j
    rw [fold_identity m _ _ (Int.emod_nonneg _ hmz.ne') (Int.emod_lt_of_pos _ hmz)
      (Int.emod_nonneg _ hmz.ne') (Int.emod_lt_of_pos _ hmz),
      emod_add_emod', emod_sub_emod', emod_two_mul', emod_two_mul']
    ring_nf
  have hsum : 6 * (m : ℤ) * ∑ j ∈ range m, |Tm m ((c + j * s) % m) - Tm m ((c' + j * s') % m)| =
      2 * (6 * ∑ j ∈ range m, Pm m ((c + c' + j * (s + s')) % m)) +
      2 * (6 * ∑ j ∈ range m, Pm m ((c - c' + j * (s - s')) % m)) -
      6 * ∑ j ∈ range m, Pm m ((2 * c + j * (2 * s)) % m) -
      6 * ∑ j ∈ range m, Pm m ((2 * c' + j * (2 * s')) % m) := by
    have h : (m : ℤ) * ∑ j ∈ range m, |Tm m ((c + j * s) % m) - Tm m ((c' + j * s') % m)| =
        ∑ j ∈ range m, (2 * Pm m ((c + c' + j * (s + s')) % m) + 2 * Pm m ((c - c' + j * (s - s')) % m)
          - Pm m ((2 * c + j * (2 * s)) % m) - Pm m ((2 * c' + j * (2 * s')) % m)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => key j)
    rw [mul_assoc, h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsum]
  have e1 := ap_sum_error m hm (c + c') (s + s')
  have e2 := ap_sum_error m hm (c - c') (s - s')
  have e3 := ap_sum_error m hm (2 * c) (2 * s)
  have e4 := ap_sum_error m hm (2 * c') (2 * s')
  unfold Wt
  rw [abs_le] at e1 e2 e3 e4 ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-! ### Averages of gcds -/

/-- `G m = ∑_{t<m} gcd(t, m)²`. -/
def Gsum (m : ℕ) : ℕ := ∑ t ∈ range m, (Nat.gcd t m) ^ 2

lemma sum_shift_periodic (f : ℤ → ℚ) (m : ℕ) (hper : ∀ x, f (x + m) = f x) (c : ℤ) :
    ∑ j ∈ range m, f (c + j) = ∑ j ∈ range m, f j := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0; simp
  have nat_case : ∀ c : ℕ, ∑ j ∈ range m, f ((c : ℤ) + j) = ∑ j ∈ range m, f j := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [← ih]
      have h1 := Finset.sum_range_succ' (fun j => f ((c : ℤ) + j)) m
      have h2 := Finset.sum_range_succ (fun j => f ((c : ℤ) + j)) m
      have h3 : f ((c : ℤ) + m) = f c := hper c
      simp only [Nat.cast_zero, add_zero, Nat.cast_succ] at h1 h2
      have e : ∀ j : ℕ, f (((c + 1 : ℕ) : ℤ) + j) = f ((c : ℤ) + (j + 1)) := by
        intro j; push_cast; ring_nf
      simp_rw [e]
      linarith
  have iter : ∀ (N : ℕ) (x : ℤ), f (x + N * m) = f x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => intro x; rw [show x + ((N + 1 : ℕ) : ℤ) * m = (x + N * m) + m by push_cast; ring,
        hper, ih]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 ≤ c + N * m := by
    refine ⟨c.natAbs, ?_⟩
    have h1 : ((c.natAbs : ℕ) : ℤ) = |c| := Int.natCast_natAbs c
    rw [h1]
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm0
    nlinarith [neg_abs_le c, abs_nonneg c]
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, (c' : ℤ) = c + N * m := ⟨(c + N * m).toNat, Int.toNat_of_nonneg hN⟩
  rw [← nat_case c']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc', show c + N * m + j = (c + j) + N * m by ring, iter]

lemma gcd_periodic (m : ℕ) (x : ℤ) : Int.gcd (x + m) m = Int.gcd x m :=
  Int.gcd_add_self_left _ _

/-- `f t = gcd(t, m)²` as a function on `ℤ`. -/
def gsq (m : ℕ) (x : ℤ) : ℚ := ((Int.gcd x m : ℕ) : ℚ) ^ 2

lemma gsq_periodic (m : ℕ) (x : ℤ) : gsq m (x + m) = gsq m x := by
  simp [gsq]

lemma sum_gsq_range (m : ℕ) : ∑ t ∈ range m, gsq m t = (Gsum m : ℚ) := by
  unfold Gsum gsq
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Int.gcd_natCast_natCast]

lemma sum_gsq_shift (m : ℕ) (c : ℤ) : ∑ j ∈ range m, gsq m (c + j) = (Gsum m : ℚ) := by
  rw [sum_shift_periodic (gsq m) m (gsq_periodic m) c, sum_gsq_range]

lemma sum_gsq_neg_shift (m : ℕ) (c : ℤ) : ∑ j ∈ range m, gsq m (c - j) = (Gsum m : ℚ) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [Gsum]
  rw [← Finset.sum_range_reflect]
  have : ∀ j ∈ range m, gsq m (c - ((m - 1 - j : ℕ) : ℤ)) = gsq m ((c - m + 1) + j) := by
    intro j hj
    have := mem_range.mp hj
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl this, sum_gsq_shift]

lemma sum_gsq_double (m : ℕ) : ∑ s ∈ range m, gsq m (2 * s) ≤ 2 * (Gsum m : ℚ) := by
  have hnn : ∀ x, 0 ≤ gsq m x := fun x => by unfold gsq; positivity
  have h1 : ∑ s ∈ range m, gsq m (2 * s) =
      ∑ t ∈ (range m).image (fun s : ℕ => 2 * s), gsq m (t : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h)]
    push_cast; rfl
  have h2 : ∑ t ∈ (range m).image (fun s : ℕ => 2 * s), gsq m (t : ℤ) ≤
      ∑ t ∈ range (m + m), gsq m (t : ℤ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; obtain ⟨s, hs, rfl⟩ := mem_image.mp hx; rw [mem_range] at hs ⊢; omega
    · intro x _ _; exact hnn x
  have h3 : ∑ t ∈ range (m + m), gsq m (t : ℤ) = 2 * (Gsum m : ℚ) := by
    rw [Finset.sum_range_add]
    have : ∑ x ∈ range m, gsq m ((m + x : ℕ) : ℤ) = Gsum m := by
      push_cast; exact sum_gsq_shift m m
    rw [this, sum_gsq_range]; ring
  linarith

/-- Averaging the gcd weight over all pairs of slopes: `∑_{s,s'<m} W(s, s') ≤ 8 m G(m)`. -/
theorem sum_Wt_le (m : ℕ) :
    ∑ s ∈ range m, ∑ s' ∈ range m, ((Wt m s s' : ℤ) : ℚ) ≤ 8 * m * (Gsum m : ℚ) := by
  have e : ∀ s s' : ℕ, ((Wt m s s' : ℤ) : ℚ) =
      2 * gsq m ((s : ℤ) + s') + 2 * gsq m ((s : ℤ) - s') + gsq m (2 * s) + gsq m (2 * s') := by
    intro s s'; unfold Wt gsq; push_cast; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_gsq_shift, sum_gsq_neg_shift]
  simp only [Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have := sum_gsq_double m
  have hm : (0 : ℚ) ≤ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hm]

/-! ### Divisor averages -/

/-- `Φ m = G(m)/m²`. -/
def Phi (m : ℕ) : ℚ := (Gsum m : ℚ) / (m : ℚ) ^ 2

lemma card_filter_dvd_range (m d : ℕ) (hd : d ∣ m) (hd0 : 0 < d) :
    ((range m).filter (fun t => d ∣ t)).card = m / d := by
  obtain ⟨e, rfl⟩ := hd
  have : (range (d * e)).filter (fun t => d ∣ t) = (range e).image (fun i => d * i) := by
    ext t
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨ht, ⟨i, rfl⟩⟩
      exact ⟨i, by nlinarith, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right _ _⟩
  rw [this, Finset.card_image_of_injective _ (fun x y h => by
    simpa [hd0.ne'] using h), card_range, Nat.mul_div_cancel_left _ hd0]

lemma Gsum_le (m : ℕ) (hm : 0 < m) : (Gsum m : ℚ) ≤ m * ∑ d ∈ m.divisors, (d : ℚ) := by
  have h1 : ∀ t ∈ range m, (((Nat.gcd t m) ^ 2 : ℕ) : ℚ) ≤
      ∑ d ∈ m.divisors, if d ∣ t then ((d : ℚ)) ^ 2 else 0 := by
    intro t _
    have hmem : Nat.gcd t m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ t then ((d : ℚ)) ^ 2 else 0)
      (fun d _ => by positivity) hmem
    simp only [Nat.gcd_dvd_left, ite_true] at this
    push_cast; exact this
  calc (Gsum m : ℚ) = ∑ t ∈ range m, (((Nat.gcd t m) ^ 2 : ℕ) : ℚ) := by unfold Gsum; push_cast; rfl
    _ ≤ ∑ t ∈ range m, ∑ d ∈ m.divisors, if d ∣ t then ((d : ℚ)) ^ 2 else 0 := Finset.sum_le_sum h1
    _ = ∑ d ∈ m.divisors, ∑ t ∈ range m, if d ∣ t then ((d : ℚ)) ^ 2 else 0 := Finset.sum_comm
    _ = ∑ d ∈ m.divisors, (m / d : ℕ) * ((d : ℚ)) ^ 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdm, -⟩ := Nat.mem_divisors.mp hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_range m d hdm hd0, nsmul_eq_mul]
    _ = m * ∑ d ∈ m.divisors, (d : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdm, -⟩ := Nat.mem_divisors.mp hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      rw [Nat.cast_div hdm (by exact_mod_cast hd0.ne')]
      field_simp

lemma Phi_le (m : ℕ) (hm : 0 < m) : Phi m ≤ ∑ d ∈ m.divisors, (1 : ℚ) / d := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have h := Gsum_le m hm
  have e : ∑ d ∈ m.divisors, (1 : ℚ) / d = ∑ d ∈ m.divisors, (d : ℚ) / m := by
    rw [← Nat.sum_div_divisors m (fun d => (1 : ℚ) / d)]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, -⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    rw [Nat.cast_div hdm (by exact_mod_cast hd0.ne')]
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  rw [e, ← Finset.sum_div, Phi, div_le_div_iff₀ (by positivity) hmq]
  nlinarith

lemma sum_inv_sq_le (K : ℕ) (hK : 1 ≤ K) : ∑ e ∈ Ioc 0 K, (1 : ℚ) / (e : ℚ) ^ 2 ≤ 2 - 1 / K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
    have key : (1 : ℚ) / ((K + 1 : ℕ) : ℚ) ^ 2 + 1 / ((K + 1 : ℕ) : ℚ) ≤ 1 / K := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma divisors_eq_filter (K m : ℕ) (hm : m ∈ Ioc 0 K) :
    m.divisors = (Ioc 0 K).filter (fun d => d ∣ m) := by
  obtain ⟨hm0, hmK⟩ := mem_Ioc.mp hm
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hd, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm0, le_trans (Nat.le_of_dvd hm0 hd) hmK⟩, hd⟩
  · rintro ⟨-, hd⟩; exact ⟨hd, hm0.ne'⟩

/-- The divisor average: `∑_{m ≤ K} Φ m ≤ 2 K`. -/
theorem sum_Phi_le (K : ℕ) : ∑ m ∈ Ioc 0 K, Phi m ≤ 2 * K := by
  rcases Nat.eq_zero_or_pos K with h | hK
  · subst h; simp
  calc ∑ m ∈ Ioc 0 K, Phi m ≤ ∑ m ∈ Ioc 0 K, ∑ d ∈ m.divisors, (1 : ℚ) / d :=
        Finset.sum_le_sum fun m hm => Phi_le m (mem_Ioc.mp hm).1
    _ = ∑ m ∈ Ioc 0 K, ∑ d ∈ Ioc 0 K, if d ∣ m then (1 : ℚ) / d else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [divisors_eq_filter K m hm, Finset.sum_filter]
    _ = ∑ d ∈ Ioc 0 K, ∑ m ∈ Ioc 0 K, if d ∣ m then (1 : ℚ) / d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 K, ((K / d : ℕ) : ℚ) * ((1 : ℚ) / d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Ioc 0 K, (K : ℚ) * ((1 : ℚ) / (d : ℚ) ^ 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : (0 : ℚ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
        have := Nat.cast_div_le (α := ℚ) (m := K) (n := d)
        calc ((K / d : ℕ) : ℚ) * ((1 : ℚ) / d) ≤ ((K : ℚ) / d) * ((1 : ℚ) / d) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (K : ℚ) * ((1 : ℚ) / (d : ℚ) ^ 2) := by field_simp
    _ = K * ∑ d ∈ Ioc 0 K, (1 : ℚ) / (d : ℚ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ K * 2 := by
        have := sum_inv_sq_le K hK
        have hKq : (0 : ℚ) < K := by exact_mod_cast hK
        have : (0 : ℚ) ≤ 1 / K := by positivity
        nlinarith
    _ = 2 * K := by ring

/-- Every `k ≥ 2` splits as `a + (k − a)` with `Φ a + Φ (k − a) ≤ 4`. -/
theorem exists_split (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 0 < a ∧ a < k ∧ Phi a + Phi (k - a) ≤ 4 := by
  have hne : (Ioc 0 (k - 1)).Nonempty := ⟨1, by simp; omega⟩
  have hrefl : ∑ a ∈ Ioc 0 (k - 1), Phi (k - a) = ∑ a ∈ Ioc 0 (k - 1), Phi a := by
    apply Finset.sum_nbij' (fun a => k - a) (fun a => k - a)
    · intro a ha; simp only [mem_Ioc] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioc] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioc] at ha; omega
    · intro a ha; simp only [mem_Ioc] at ha; omega
    · intro a _; rfl
  have hsum : ∑ a ∈ Ioc 0 (k - 1), (Phi a + Phi (k - a)) ≤ ∑ _a ∈ Ioc 0 (k - 1), (4 : ℚ) := by
    rw [Finset.sum_add_distrib, hrefl, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have := sum_Phi_le (k - 1)
    simp only [Nat.sub_zero]
    linarith
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  simp only [mem_Ioc] at ha
  exact ⟨a, ha.1, by omega, hle⟩

end LatinImbalance
