import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! The arithmetic core: a multiplicative, periodic, divisor-closed predicate modulo a prime
that holds at 2 and 3 holds at every nonzero residue, unless the modulus is below 6050 (where a
checked table of derivations of `d - 1` takes over). -/

namespace PrimeSupport

/-- A predicate on natural numbers that depends only on the residue modulo `d`, is closed under
products, fails at 0, and is closed under prime divisors of least positive residues. -/
structure Closed (d : ℕ) (M : ℕ → Prop) : Prop where
  one : M 1
  mul : ∀ a b, M a → M b → M (a * b)
  mod : ∀ a, M a ↔ M (a % d)
  zero : ¬ M 0
  div : ∀ x p, 0 < x → x < d → M x → p.Prime → p ∣ x → M p

namespace Closed

variable {d : ℕ} {M : ℕ → Prop}

lemma not_dvd (h : Closed d M) {a : ℕ} (ha : M a) : ¬ d ∣ a := by
  intro hd
  have := (h.mod a).1 ha
  rw [Nat.mod_eq_zero_of_dvd hd] at this
  exact h.zero this

lemma pow (h : Closed d M) {a : ℕ} (ha : M a) (k : ℕ) : M (a ^ k) := by
  induction k with
  | zero => simpa using h.one
  | succ k ih => rw [pow_succ]; exact h.mul _ _ ih ha

lemma congr (h : Closed d M) {a b : ℕ} (hab : a % d = b % d) : M a ↔ M b := by
  rw [h.mod a, h.mod b, hab]

lemma cancel (h : Closed d M) (hd : d.Prime) {a b : ℕ} (hab : M (a * b)) (ha : M a) : M b := by
  have hcop : Nat.Coprime a d :=
    ((Nat.Prime.coprime_iff_not_dvd hd).2 (h.not_dvd ha)).symm
  have hf : a ^ (d - 1) % d = 1 % d := by
    have := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hd] at this
    exact this
  have h1 : M (a ^ (d - 2) * (a * b)) := h.mul _ _ (h.pow ha _) hab
  refine (h.congr ?_).1 h1
  have e : a ^ (d - 2) * (a * b) = a ^ (d - 1) * b := by
    have : d - 1 = (d - 2) + 1 := by have := hd.two_le; omega
    rw [this, pow_succ]; ring
  rw [e, Nat.mul_mod, hf, ← Nat.mul_mod, one_mul]

lemma of_factors (h : Closed d M) :
    ∀ y : ℕ, 0 < y → (∀ p : ℕ, p.Prime → p ∣ y → M p) → M y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy hp
    rcases Nat.lt_or_ge y 2 with h2 | h2
    · have : y = 1 := by omega
      subst this; exact h.one
    · obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
      obtain ⟨k, rfl⟩ := pd
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
      refine h.mul _ _ (hp p pp (dvd_mul_right _ _)) (ih k ?_ hk ?_)
      · nlinarith [pp.two_le]
      · intro q hq hqk; exact hp q hq (Dvd.dvd.mul_left hqk p)

lemma of_dvd (h : Closed d M) {x y : ℕ} (hx : 0 < x) (hxd : x < d) (hM : M x) (hy : y ∣ x) :
    M y :=
  h.of_factors y (Nat.pos_of_dvd_of_pos hy hx)
    (fun p pp hpy => h.div x p hx hxd hM pp (hpy.trans hy))

end Closed

/-- The data of a least positive nonmember `n` of a closed predicate modulo the prime `d`. -/
structure Least (d : ℕ) (M : ℕ → Prop) (n : ℕ) : Prop where
  closed : Closed d M
  prime : d.Prime
  pos : 0 < n
  lt : n < d
  not_mem : ¬ M n
  below : ∀ x, 0 < x → x < n → M x

namespace Least

variable {d n : ℕ} {M : ℕ → Prop}

lemma nprime (L : Least d M n) : n.Prime := by
  by_contra hnp
  apply L.not_mem
  apply L.closed.of_factors n L.pos
  intro p pp hpn
  apply L.below p pp.pos
  rcases eq_or_lt_of_le (Nat.le_of_dvd L.pos hpn) with rfl | hlt
  · exact absurd pp hnp
  · exact hlt

lemma mod_pos (L : Least d M n) : 0 < d % n := by
  rcases Nat.eq_zero_or_pos (d % n) with h0 | h0
  · exfalso
    have hdvd : n ∣ d := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime L.prime).1 hdvd with h1 | h1
    · exact L.nprime.one_lt.ne' h1
    · exact L.lt.ne h1
  · exact h0

/-- Fact 0: the class of -1 is not a member. -/
lemma not_neg_one (L : Least d M n) : ¬ M (d - 1) := by
  intro hm
  have hr0 := L.mod_pos
  have hrn : d % n < n := Nat.mod_lt _ L.pos
  have hMr : M (d % n) := L.below _ hr0 hrn
  have hdiv := Nat.div_add_mod d n
  set r := d % n with hr
  have hrd : r < d := lt_trans hrn L.lt
  have h1 : M ((d - 1) * r) := L.closed.mul _ _ hm hMr
  have e : (d - 1) * r = (d - r) + d * (r - 1) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hr']
    have a1 : (d' + 1 - 1) * (r' + 1) = d' * r' + d' := by
      simp only [Nat.add_sub_cancel]; ring
    have a2 : (d' + 1) * (r' + 1 - 1) = d' * r' + r' := by
      simp only [Nat.add_sub_cancel]; ring
    rw [a1, a2]; omega
  have h2 : M (d - r) := by
    refine (L.closed.congr ?_).1 h1
    rw [e, Nat.add_mul_mod_self_left]
  have h3 : d - r = n * (d / n) := by omega
  exact L.not_mem (L.closed.div (d - r) n (by omega) (by omega) h2 L.nprime ⟨d / n, h3⟩)

variable (h2 : M 2)
include h2

lemma n_ne_two (L : Least d M n) : n ≠ 2 := by
  rintro rfl; exact L.not_mem h2

lemma n_odd (L : Least d M n) : n % 2 = 1 := by
  rcases L.nprime.eq_two_or_odd with h | h
  · exact absurd h (L.n_ne_two h2)
  · exact h

lemma d_odd (L : Least d M n) : d % 2 = 1 := by
  rcases L.prime.eq_two_or_odd with h | h
  · exfalso; exact L.closed.not_dvd h2 (by rw [h])
  · exact h

/-- Fact 1: no odd member below `d` is congruent to `-d` modulo `n`. -/
lemma odd_bad (L : Least d M n) {s : ℕ} (hs : M s) (hsd : s < d) (hdvd : n ∣ d + s)
    (hodd : s % 2 = 1) : False := by
  have hdo := L.d_odd h2
  obtain ⟨x, hx⟩ : ∃ x, d + s = 2 * x := ⟨(d + s) / 2, by omega⟩
  have hM2x : M (2 * x) := by
    refine (L.closed.congr ?_).1 hs
    rw [← hx, Nat.add_mod_left]
  have hMx : M x := L.closed.cancel L.prime hM2x h2
  have hnx : n ∣ x := by
    have : n ∣ 2 * x := hx ▸ hdvd
    rcases (Nat.Prime.dvd_mul L.nprime).1 this with h | h
    · exfalso
      have := Nat.le_of_dvd (by norm_num) h
      have := L.nprime.two_le
      exact L.n_ne_two h2 (by omega)
    · exact h
  exact L.not_mem (L.closed.div x n (by omega) (by omega) hMx L.nprime hnx)

/-- Nonmembers below `2n` are primes. -/
lemma small_mem (L : Least d M n) {y : ℕ} (hy : 0 < y) (hyn : y < 2 * n) (hnp : ¬ y.Prime) :
    M y := by
  apply L.closed.of_factors y hy
  intro p pp hpy
  apply L.below p pp.pos
  obtain ⟨c, rfl⟩ := hpy
  have hc : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with hc | hc
    · interval_cases c
      · simp at hy
      · rw [mul_one] at hnp; exact absurd pp hnp
    · exact hc
  nlinarith

lemma nonmem_odd (L : Least d M n) {y : ℕ} (hy : 0 < y) (hyn : y < 2 * n) (hM : ¬ M y) :
    y % 2 = 1 := by
  have hp : y.Prime := by
    by_contra hnp; exact hM (L.small_mem h2 hy hyn hnp)
  rcases hp.eq_two_or_odd with h | h
  · subst h; exact absurd h2 hM
  · exact h

/-- Fact 2: the least nonmember exceeds `sqrt (d/2)`. -/
lemma lt_two_sq (L : Least d M n) (hn5 : 5 ≤ n) : d < 2 * n * n := by
  by_contra hcon
  have hdn : 2 * n * n ≤ d := not_lt.1 hcon
  have hno := L.n_odd h2
  have hr0 := L.mod_pos
  have hrn : d % n < n := Nat.mod_lt _ L.pos
  have hdiv := Nat.div_add_mod d n
  set r := d % n with hr
  -- s₀ = n - r, written additively
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 + r = n := ⟨n - r, by omega⟩
  have hs0pos : 0 < s0 := by omega
  have hs0n : s0 < n := by omega
  have hdvd0 : n ∣ d + s0 := ⟨d / n + 1, by rw [mul_add, mul_one]; omega⟩
  have hnn : n * n ≤ d := by nlinarith
  have hnd : n < d := L.lt
  have hs0even : s0 % 2 = 0 := by
    by_contra hodd
    exact L.odd_bad h2 (L.below s0 hs0pos hs0n) (by omega) hdvd0 (by omega)
  obtain ⟨hh, hhh⟩ : ∃ hh, s0 = 2 * hh := ⟨s0 / 2, by omega⟩
  have hhpos : 0 < hh := by omega
  rcases Nat.mod_two_eq_zero_or_one hh with hhe | hho
  · -- s = (n - hh) * (n - 2)
    obtain ⟨a, ha⟩ : ∃ a, a + hh = n := ⟨n - hh, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, b + 2 = n := ⟨n - 2, by omega⟩
    have hMa : M a := L.below a (by omega) (by omega)
    have hMb : M b := L.below b (by omega) (by omega)
    have hab : a * b < n * n := by
      have : a < n := by omega
      have : b < n := by omega
      nlinarith
    have hid : a * b + n * (hh + 2) = n * n + 2 * hh := by
      have ha' : (a : ℤ) + hh = n := by exact_mod_cast ha
      have hb' : (b : ℤ) + 2 = n := by exact_mod_cast hb
      have : (a : ℤ) * b + n * (hh + 2) = n * n + 2 * hh := by
        linear_combination (b : ℤ) * ha' + ((n : ℤ) - hh) * hb'
      exact_mod_cast this
    have hdvd : n ∣ d + a * b := by
      have h1 : n ∣ (d + a * b) + n * (hh + 2) := by
        have : (d + a * b) + n * (hh + 2) = (d + s0) + n * n := by omega
        rw [this]; exact Dvd.dvd.add hdvd0 (dvd_mul_right n n)
      exact (Nat.dvd_add_left (dvd_mul_right n (hh + 2))).1 h1
    have hodd : (a * b) % 2 = 1 := by
      have : a % 2 = 1 := by omega
      have : b % 2 = 1 := by omega
      rw [Nat.mul_mod]; simp [*]
    exact L.odd_bad h2 (L.closed.mul _ _ hMa hMb) (by omega) hdvd hodd
  · by_cases hp2 : (n + 2).Prime
    · -- k = (hh + n) / 2
      obtain ⟨k, hk⟩ : ∃ k, hh + n = 2 * k := ⟨(hh + n) / 2, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one k with hke | hko
      · obtain ⟨a, ha⟩ : ∃ a, a + k = n := ⟨n - k, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, b + 4 = n := ⟨n - 4, by omega⟩
        have hMa : M a := L.below a (by omega) (by omega)
        have hMb : M b := L.below b (by omega) (by omega)
        have hab : a * b < n * n := by
          have : a < n := by omega
          have : b < n := by omega
          nlinarith
        have hid : a * b + n * (k + 4) = n * n + 4 * k := by
          have ha' : (a : ℤ) + k = n := by exact_mod_cast ha
          have hb' : (b : ℤ) + 4 = n := by exact_mod_cast hb
          have : (a : ℤ) * b + n * (k + 4) = n * n + 4 * k := by
            linear_combination (b : ℤ) * ha' + ((n : ℤ) - k) * hb'
          exact_mod_cast this
        have hdvd : n ∣ d + a * b := by
          have h1 : n ∣ (d + a * b) + n * (k + 4) := by
            have : (d + a * b) + n * (k + 4) = (d + s0) + (n * n + n * 2) := by omega
            rw [this]
            exact Dvd.dvd.add hdvd0 (Dvd.dvd.add (dvd_mul_right n n) (dvd_mul_right n 2))
          exact (Nat.dvd_add_left (dvd_mul_right n (k + 4))).1 h1
        have hodd : (a * b) % 2 = 1 := by
          have : a % 2 = 1 := by omega
          have : b % 2 = 1 := by omega
          rw [Nat.mul_mod]; simp [*]
        exact L.odd_bad h2 (L.closed.mul _ _ hMa hMb) (by omega) hdvd hodd
      · have hp4 : ¬ (n + 4).Prime := by
          intro hp4
          have hn3 : n % 3 ≠ 0 := by
            intro h0
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three L.nprime).1
              (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hn23 : (n + 2) % 3 ≠ 0 := by
            intro h0
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).1
              (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hn43 : (n + 4) % 3 = 0 := by
            rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp4).1
            (Nat.dvd_of_mod_eq_zero hn43)
          omega
        have hM4 : M (n + 4) := L.small_mem h2 (by omega) (by omega) hp4
        have hMk : M k := L.below k (by omega) (by omega)
        have hlt : k * (n + 4) < d := by
          have : k < n := by omega
          nlinarith
        have hdvd : n ∣ d + k * (n + 4) := by
          have : d + k * (n + 4) = (d + s0) + n * (k + 2) := by
            have : k * (n + 4) = n * k + 4 * k := by ring
            have : n * (k + 2) = n * k + 2 * n := by ring
            omega
          rw [this]; exact Dvd.dvd.add hdvd0 (dvd_mul_right n _)
        have hodd : (k * (n + 4)) % 2 = 1 := by
          have : (n + 4) % 2 = 1 := by omega
          rw [Nat.mul_mod]; simp [*]
        exact L.odd_bad h2 (L.closed.mul _ _ hMk hM4) hlt hdvd hodd
    · have hM2' : M (n + 2) := L.small_mem h2 (by omega) (by omega) hp2
      have hMh : M hh := L.below hh hhpos (by omega)
      have hlt : hh * (n + 2) < d := by
        have : hh < n := by omega
        nlinarith
      have hdvd : n ∣ d + hh * (n + 2) := by
        have : d + hh * (n + 2) = (d + s0) + n * hh := by
          have : hh * (n + 2) = n * hh + 2 * hh := by ring
          omega
        rw [this]; exact Dvd.dvd.add hdvd0 (dvd_mul_right n _)
      have hodd : (hh * (n + 2)) % 2 = 1 := by
        have : (n + 2) % 2 = 1 := by omega
        rw [Nat.mul_mod]; simp [*]
      exact L.odd_bad h2 (L.closed.mul _ _ hMh hM2') hlt hdvd hodd

/-- Fact 3: the least nonmember is below 56. -/
lemma n_lt (L : Least d M n) (hn5 : 5 ≤ n) : n < 56 := by
  by_contra hcon
  have hn56 : 56 ≤ n := not_lt.1 hcon
  have hd2 := L.lt_two_sq h2 hn5
  have hnd := L.lt
  -- B = sqrt d, A = B + 1
  set B := Nat.sqrt d with hB
  have hB1 : B * B ≤ d := Nat.sqrt_le d
  have hB2 : d < (B + 1) * (B + 1) := Nat.lt_succ_sqrt d
  have hB3 : 2 * B < 3 * n := by
    by_contra hc
    have h1 : 3 * n ≤ 2 * B := not_lt.1 hc
    have h2' := Nat.mul_le_mul h1 h1
    have e1 : 3 * n * (3 * n) = 9 * (n * n) := by ring
    have e2 : 2 * B * (2 * B) = 4 * (B * B) := by ring
    have e3 : 2 * n * n = 2 * (n * n) := by ring
    omega
  have hB7 : 7 ≤ B := by
    by_contra hc
    have h1 : B ≤ 6 := by omega
    have h2' : (B + 1) * (B + 1) ≤ 7 * 7 := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨j, hj⟩ : ∃ j, d + j = (B + 1) * (B + 1) := ⟨(B + 1) * (B + 1) - d, by omega⟩
  have hjpos : 0 < j := by omega
  have hjle : j ≤ 2 * B + 1 := by
    have e1 : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by ring
    omega
  set t := Nat.sqrt j with ht
  have ht1 : t * t ≤ j := Nat.sqrt_le j
  have ht2 : j < (t + 1) * (t + 1) := Nat.lt_succ_sqrt j
  have ht4 : 4 * t + 4 < n := by
    by_contra hc
    have h1 : n ≤ 4 * t + 4 := not_lt.1 hc
    obtain ⟨m, hm⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h2' : m ≤ 4 * t := by omega
    have h3 : m * m ≤ (4 * t) * (4 * t) := Nat.mul_le_mul h2' h2'
    have h4 : (4 * t) * (4 * t) = 16 * (t * t) := by ring
    have h6 : 52 ≤ m := by omega
    have h7 : 52 * m ≤ m * m := Nat.mul_le_mul_right m h6
    omega
  have htB : t + 1 < B := by
    by_contra hc
    have h1 : B ≤ t + 1 := not_lt.1 hc
    obtain ⟨b', hb'⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
    have h2' : b' ≤ t := by omega
    have h3 : b' * b' ≤ t * t := Nat.mul_le_mul h2' h2'
    have h6 : 6 ≤ b' := by omega
    have h7 : 6 * b' ≤ b' * b' := Nat.mul_le_mul_right b' h6
    omega
  -- the parity statement for a = t + 1 + c, c ∈ {0, 1}
  have key : ∀ c : ℕ, c ≤ 1 → (B + 1 + (t + 1 + c)) % 2 = 1 := by
    intro c hc
    set a := t + 1 + c with ha
    have haj : j < a * a := by
      have : (t + 1) * (t + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hajn : a * a < j + n := by
      have h1 : a ≤ t + 2 := by omega
      have h2' : a * a ≤ (t + 2) * (t + 2) := Nat.mul_le_mul h1 h1
      have h3 : (t + 2) * (t + 2) = t * t + 4 * t + 4 := by ring
      omega
    obtain ⟨x, hx⟩ : ∃ x, x + j = a * a := ⟨a * a - j, by omega⟩
    have hxpos : 0 < x := by omega
    have hxn : x < n := by omega
    have hMx : M x := L.below x hxpos hxn
    obtain ⟨u, hu⟩ : ∃ u, u + a = B + 1 := ⟨B + 1 - a, by omega⟩
    have hupos : 0 < u := by omega
    set v := B + 1 + a with hv
    have huv : u * v + x = d := by
      have hu' : (u : ℤ) + a = B + 1 := by exact_mod_cast hu
      have hx' : (x : ℤ) + j = a * a := by exact_mod_cast hx
      have hj' : (d : ℤ) + j = (B + 1) * (B + 1) := by exact_mod_cast hj
      have hv' : (v : ℤ) = B + 1 + a := by rw [hv]; push_cast; ring
      have : (u : ℤ) * v + x = d := by
        rw [hv']
        linear_combination ((B : ℤ) + 1 + a) * hu' + hx' - hj'
      exact_mod_cast this
    have hnotM : ¬ M (u * v) := by
      intro hMuv
      have e : x * (d - 1) = u * v + d * (x - 1) := by
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [hd'] at huv ⊢
        simp only [Nat.add_sub_cancel]
        have a1 : (x' + 1) * d' = x' * d' + d' := by ring
        have a2 : (d' + 1) * x' = x' * d' + x' := by ring
        rw [a1, a2]; omega
      have h1 : M (x * (d - 1)) := by
        refine (L.closed.congr ?_).2 hMuv
        rw [e, Nat.add_mul_mod_self_left]
      exact L.not_neg_one (L.closed.cancel L.prime h1 hMx)
    have hvn : v < 2 * n := by omega
    have hun : u < 2 * n := by omega
    have hpar : v % 2 = u % 2 := by omega
    by_cases hMu : M u
    · have hMv : ¬ M v := fun hMv => hnotM (L.closed.mul _ _ hMu hMv)
      exact L.nonmem_odd h2 (by omega) hvn hMv
    · have := L.nonmem_odd h2 hupos hun hMu
      omega
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  omega

end Least

/-! ### The checked table -/

/-- A derivation step `(i, e, j, f, y)`: with `z = known[i]^e * known[j]^f % d`, the divisor `y`
of `z` is appended to the known members. -/
abbrev Step := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Either a nontrivial divisor of `d` (first component at least 2) or a derivation. -/
abbrev Entry := ℕ × List Step

def runSteps (d : ℕ) : List ℕ → List Step → Bool
  | known, [] => known.contains (d - 1)
  | known, (i, e, j, f, y) :: rest =>
      (y != 0 && (known.getD i 1 ^ e * known.getD j 1 ^ f) % d % y == 0) &&
        runSteps d (known ++ [y]) rest

def checkEntry (d : ℕ) (e : Entry) : Bool :=
  if 2 ≤ e.1 then (decide (e.1 < d) && d % e.1 == 0) else runSteps d [2, 3] e.2

def checkFrom : ℕ → List Entry → Bool
  | _, [] => true
  | s, e :: es => (s == 23 || checkEntry s e) && checkFrom (s + 1) es

lemma getD_mem {M : ℕ → Prop} (h1 : M 1) (known : List ℕ) (hk : ∀ x ∈ known, M x) (i : ℕ) :
    M (known.getD i 1) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : known[i]? with
  | none => simpa using h1
  | some x => simpa using hk x (List.mem_of_getElem? hi)

lemma runSteps_sound {d : ℕ} {M : ℕ → Prop} (h : Closed d M) (hd : d.Prime) :
    ∀ (steps : List Step) (known : List ℕ), (∀ x ∈ known, M x) →
      runSteps d known steps = true → M (d - 1) := by
  intro steps
  induction steps with
  | nil =>
    intro known hk hrun
    simp only [runSteps, List.contains_iff_mem] at hrun
    exact hk _ hrun
  | cons s rest ih =>
    intro known hk hrun
    obtain ⟨i, e, j, f, y⟩ := s
    simp only [runSteps, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hrun
    obtain ⟨⟨hy0, hyz⟩, hrest⟩ := hrun
    set z := (known.getD i 1 ^ e * known.getD j 1 ^ f) % d with hz
    have hMz : M z :=
      (h.mod _).1 (h.mul _ _ (h.pow (getD_mem h.one known hk i) e)
        (h.pow (getD_mem h.one known hk j) f))
    have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h0 => h.zero (h0 ▸ hMz))
    have hzd : z < d := Nat.mod_lt _ hd.pos
    have hMy : M y := h.of_dvd hzpos hzd hMz (Nat.dvd_of_mod_eq_zero hyz)
    apply ih (known ++ [y]) _ hrest
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hk x hx
    · rw [List.mem_singleton.1 hx]; exact hMy

lemma checkEntry_sound {d : ℕ} {M : ℕ → Prop} (h : Closed d M) (hd : d.Prime) (h2 : M 2)
    (h3 : M 3) (e : Entry) (he : checkEntry d e = true) : M (d - 1) := by
  unfold checkEntry at he
  split_ifs at he with hw
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rcases (Nat.dvd_prime hd).1 (Nat.dvd_of_mod_eq_zero he.2) with h1 | h1
    · omega
    · omega
  · apply runSteps_sound h hd e.2 [2, 3] _ he
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact h2
    · exact h3

lemma checkFrom_spec : ∀ (L : List Entry) (s : ℕ), checkFrom s L = true →
    ∀ d, s ≤ d → d < s + L.length → d = 23 ∨ ∃ e, checkEntry d e = true := by
  intro L
  induction L with
  | nil => intro s _ d h1 h2; simp at h2; omega
  | cons e es ih =>
    intro s hc d h1 h2
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases hc.1 with h23 | hce
      · exact Or.inl h23
      · exact Or.inr ⟨e, hce⟩
    · exact ih (s + 1) hc.2 d hlt (by simp only [List.length_cons] at h2; omega)

end PrimeSupport
