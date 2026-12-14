import PrimeSupport.PrimeSupportOneModulusStatements
import PrimeSupport.PrimeSupportOneModulusTable

/-! Proofs of the statements of `PrimeSupportOneModulusStatements`. -/

namespace PrimeSupport

/-- The nonzero squares modulo 23 as a list, for kernel-evaluated finite checks. -/
def squaresList : List ℕ := [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]

lemma mem_squares23 {x : ℕ} : x ∈ squares23 ↔ x ∈ squaresList := by
  simp [squares23, squaresList]

lemma sq_pow : ∀ y ∈ squaresList, ∃ k ∈ List.range 11, 2 ^ (k + 1) % 23 = y := by decide

lemma sq_neg : ∀ y, y < 23 → y ≠ 0 → y ∉ squaresList → ∃ q ∈ squaresList, y * q % 23 = 22 := by
  decide

lemma sq_mul : ∀ a ∈ squaresList, ∀ b ∈ squaresList, a * b % 23 ∈ squaresList := by decide

lemma sq_lt : ∀ a ∈ squaresList, 0 < a ∧ a < 23 := by decide

lemma sq_factor : ∀ x ∈ squaresList, ∀ p, p < 23 → p.Prime → p ∣ x →
    p ∈ squaresList ∧ (p = 2 ∨ p = 3 ∨ p = 13) := by decide

lemma sq_primes : ∀ p, p < 23 → p.Prime → p ∈ squaresList → (p = 2 ∨ p = 3 ∨ p = 13) := by
  decide

lemma sq_roots : ∀ y ∈ squaresList, ∃ r, r < 23 ∧ r ≠ 0 ∧ r * r % 23 = y := by decide

lemma sq_of_root : ∀ r, r < 23 → r ≠ 0 → r * r % 23 ∈ squaresList := by decide

/-- A closed predicate that is not everything has a least positive nonmember. -/
lemma exists_least {d : ℕ} {M : ℕ → Prop} (hd : d.Prime) (h : Closed d M)
    (hall : ¬ ∀ x, 0 < x → x < d → M x) : ∃ n, Least d M n := by
  push Not at hall
  have hex : ∃ n, 0 < n ∧ ¬ M n := by
    obtain ⟨x, hx, _, hM⟩ := hall; exact ⟨x, hx, hM⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, (0 < n ∧ ¬ M n) ∧ ∀ m, m < n → ¬ (0 < m ∧ ¬ M m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨n, h, hd, hn.1, ?_, hn.2, ?_⟩
  · obtain ⟨x, hx, hxd, hM⟩ := hall
    refine lt_of_le_of_lt ?_ hxd
    by_contra hc
    exact hmin x (not_le.1 hc) ⟨hx, hM⟩
  · intro x hx hxn
    by_contra hM
    exact hmin x hxn ⟨hx, hM⟩

/-- The arithmetic core. -/
theorem core {d : ℕ} {M : ℕ → Prop} (hd : d.Prime) (h : Closed d M) (h2 : M 2) (h3 : M 3) :
    (∀ x, 0 < x → x < d → M x) ∨ (d = 23 ∧ ∀ x, M x ↔ x % 23 ∈ squares23) := by
  by_cases hall : ∀ x, 0 < x → x < d → M x
  · exact Or.inl hall
  · right
    obtain ⟨n, L⟩ := exists_least hd h hall
    have hn5 : 5 ≤ n := by
      by_contra hc
      have hpos := L.pos
      have h4 : M 4 := h.mul 2 2 h2 h2
      have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact L.not_mem h.one
      · exact L.not_mem h2
      · exact L.not_mem h3
      · exact L.not_mem h4
    have hn56 := L.n_lt h2 hn5
    have hd2 := L.lt_two_sq h2 hn5
    have hnd := L.lt
    have hd6050 : d < 6050 := by
      have h1 : n ≤ 55 := by omega
      have h2' : n * n ≤ 55 * 55 := Nat.mul_le_mul h1 h1
      have e : 2 * n * n = 2 * (n * n) := by ring
      omega
    have hneg := L.not_neg_one
    rcases table d (by omega) hd6050 with rfl | ⟨e, he⟩
    · refine ⟨rfl, ?_⟩
      have hneg22 : ¬ M 22 := hneg
      intro x
      constructor
      · intro hMx
        rw [mem_squares23]
        by_contra hnot
        have hMy := (h.mod x).1 hMx
        have hy0 : x % 23 ≠ 0 := fun h0 => h.zero (h0 ▸ hMy)
        obtain ⟨q, hq, hyq⟩ := sq_neg (x % 23) (Nat.mod_lt _ (by norm_num)) hy0 hnot
        obtain ⟨k, _, hk⟩ := sq_pow q hq
        have hMq : M q := hk ▸ (h.mod _).1 (h.pow h2 (k + 1))
        exact hneg22 (hyq ▸ (h.mod _).1 (h.mul _ _ hMy hMq))
      · intro hx
        rw [mem_squares23] at hx
        obtain ⟨k, _, hk⟩ := sq_pow _ hx
        exact (h.mod x).2 (hk ▸ (h.mod _).1 (h.pow h2 (k + 1)))
    · exact absurd (checkEntry_sound h hd h2 h3 e he) hneg

/-! ### Subgroups of the units -/

lemma mem_closed {d : ℕ} (hd : d.Prime) (H : Subgroup (ZMod d)ˣ) (hc : DivisorClosed H) :
    Closed d (Mem H) := by
  have : Fact d.Prime := ⟨hd⟩
  refine ⟨⟨1, H.one_mem, by simp⟩, ?_, ?_, ?_, hc⟩
  · rintro a b ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u * v, H.mul_mem hu hv, by rw [Units.val_mul, eu, ev, Nat.cast_mul]⟩
  · intro a
    unfold Mem
    rw [ZMod.natCast_mod]
  · rintro ⟨u, _, eu⟩
    exact u.ne_zero (by simp at eu)

lemma top_of_all {d : ℕ} (hd : d.Prime) (H : Subgroup (ZMod d)ˣ)
    (hall : ∀ x, 0 < x → x < d → Mem H x) : H = ⊤ := by
  have : Fact d.Prime := ⟨hd⟩
  rw [eq_top_iff]
  intro u _
  have hx0 : 0 < (u : ZMod d).val := (ZMod.val_pos).2 u.ne_zero
  obtain ⟨v, hv, ev⟩ := hall _ hx0 (ZMod.val_lt _)
  have : v = u := Units.ext (by rw [ev, ZMod.natCast_zmod_val])
  exact this ▸ hv

theorem minusOne : MinusOne := by
  intro d hd H hc hm
  by_contra hne
  have h := mem_closed hd H hc
  have hall : ¬ ∀ x, 0 < x → x < d → Mem H x := fun hall => hne (top_of_all hd H hall)
  obtain ⟨n, L⟩ := exists_least hd h hall
  exact L.not_neg_one hm

theorem twoThree : TwoThree := by
  intro d hd H hc h2 h3
  rcases core hd (mem_closed hd H hc) h2 h3 with hall | h23
  · exact Or.inl (top_of_all hd H hall)
  · exact Or.inr h23

/-- Membership in the group of squares modulo 23. -/
lemma mem_squares (x : ℕ) :
    Mem (powMonoidHom 2 : (ZMod 23)ˣ →* (ZMod 23)ˣ).range x ↔ x % 23 ∈ squaresList := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  constructor
  · rintro ⟨u, ⟨v, hv⟩, eu⟩
    have hv' : v ^ 2 = u := hv
    set r := (v : ZMod 23).val with hr
    have hr23 : r < 23 := ZMod.val_lt _
    have hr0 : r ≠ 0 := by
      intro h0
      exact v.ne_zero ((ZMod.val_eq_zero _).1 h0)
    have hcast : ((r * r : ℕ) : ZMod 23) = (x : ZMod 23) := by
      rw [Nat.cast_mul, hr, ZMod.natCast_zmod_val, ← eu, ← hv', Units.val_pow_eq_pow_val, sq]
    have hmod : r * r % 23 = x % 23 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcast
    rw [← hmod]
    exact sq_of_root r hr23 hr0
  · intro hx
    obtain ⟨r, hr23, hr0, hrr⟩ := sq_roots _ hx
    have hne : (r : ZMod 23) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff r 23).1 h0
      exact hr0 (Nat.eq_zero_of_dvd_of_lt this hr23)
    refine ⟨(Units.mk0 (r : ZMod 23) hne) ^ 2, ⟨Units.mk0 (r : ZMod 23) hne, rfl⟩, ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, sq, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rw [hrr])

theorem exception23 : Exception23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  refine ⟨⟨(powMonoidHom 2 : (ZMod 23)ˣ →* (ZMod 23)ˣ).range, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x p hx hxd hM pp hpx
    rw [mem_squares] at hM ⊢
    rw [Nat.mod_eq_of_lt hxd] at hM
    have hp23 : p < 23 := lt_of_le_of_lt (Nat.le_of_dvd hx hpx) hxd
    rw [Nat.mod_eq_of_lt hp23]
    exact (sq_factor x hM p hp23 pp hpx).1
  · rw [mem_squares]; decide
  · rw [mem_squares]; decide
  · intro htop
    have h5 : (5 : ZMod 23) ≠ 0 := by
      intro h0
      have h := (ZMod.natCast_eq_zero_iff 5 23).1 (by exact_mod_cast h0)
      omega
    have hmem : Mem (powMonoidHom 2 : (ZMod 23)ˣ →* (ZMod 23)ˣ).range 5 :=
      ⟨Units.mk0 5 h5, by rw [htop]; exact Subgroup.mem_top _, by simp⟩
    rw [mem_squares] at hmem
    revert hmem; decide
  · intro x hx
    rw [mem_squares23]
    revert x; decide

/-! ### The reach of 2 and 3 -/

lemma reach_range {d : ℕ} (hd : d.Prime) (h5 : 5 ≤ d) {x : ℕ} (hx : Reach d x) :
    0 < x ∧ x < d := by
  induction hx with
  | two => omega
  | three => omega
  | mul _ _ iha ihb =>
    rename_i a b
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hd.pos⟩
    intro h0
    rcases (Nat.Prime.dvd_mul hd).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · have := Nat.le_of_dvd iha.1 h; omega
    · have := Nat.le_of_dvd ihb.1 h; omega
  | factor _ hx0 pp hpx ih =>
    exact ⟨pp.pos, lt_of_le_of_lt (Nat.le_of_dvd hx0 hpx) ih.2⟩

lemma reach_pow {d : ℕ} (h3 : 2 < d) : ∀ k : ℕ, Reach d (2 ^ (k + 1) % d) := by
  intro k
  induction k with
  | zero => simpa [Nat.mod_eq_of_lt h3] using (Reach.two : Reach d 2)
  | succ k ih =>
    have := Reach.mul ih (Reach.two : Reach d 2)
    rwa [Nat.mod_mul_mod, ← pow_succ] at this

lemma reach_closed {d : ℕ} (hd : d.Prime) (h5 : 5 ≤ d) :
    Closed d (fun x => Reach d (x % d)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1 = 2^(d-1) mod d
    have hcop : Nat.Coprime 2 d := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hd).2
        (fun hdvd => by have := Nat.le_of_dvd (by norm_num) hdvd; omega)
    have hf : 2 ^ (d - 1) % d = 1 % d := by
      have := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hd] at this
      exact this
    have hk := reach_pow (d := d) (by omega) (d - 2)
    have e : d - 2 + 1 = d - 1 := by omega
    rw [e, hf] at hk
    exact hk
  · intro a b ha hb
    have := Reach.mul ha hb
    rwa [← Nat.mul_mod] at this
  · intro a
    show Reach d (a % d) ↔ Reach d (a % d % d)
    rw [Nat.mod_mod]
  · intro h0
    have := (reach_range hd h5 h0).1
    simp at this
  · intro x p hx hxd hM pp hpx
    have hM' : Reach d x := by
      have : Reach d (x % d) := hM
      rwa [Nat.mod_eq_of_lt hxd] at this
    have hp : Reach d p := Reach.factor hM' hx pp hpx
    show Reach d (p % d)
    rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hx hpx) hxd)]

lemma reach23 (x : ℕ) : Reach 23 x ↔ x ∈ squares23 := by
  rw [mem_squares23]
  constructor
  · intro hx
    induction hx with
    | two => decide
    | three => decide
    | mul _ _ iha ihb => exact sq_mul _ iha _ ihb
    | factor _ hx0 pp hpx ih =>
      rename_i y p _
      have hy := (sq_lt _ ih).2
      exact (sq_factor _ ih _ (lt_of_le_of_lt (Nat.le_of_dvd hx0 hpx) hy) pp hpx).1
  · intro hx
    obtain ⟨k, _, hk⟩ := sq_pow x hx
    exact hk ▸ reach_pow (d := 23) (by norm_num) k

theorem reachAll : ReachAll := by
  refine ⟨?_, reach23⟩
  intro d hd h5
  constructor
  · rintro hall rfl
    have h5r := hall 5 (by norm_num) (by norm_num)
    rw [reach23, mem_squares23] at h5r
    revert h5r; decide
  · intro hne x hx hxd
    have hc := reach_closed hd h5
    have h2 : Reach d (2 % d) := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact Reach.two
    have h3 : Reach d (3 % d) := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact Reach.three
    rcases core hd hc h2 h3 with hall | h23
    · have := hall x hx hxd
      rwa [Nat.mod_eq_of_lt hxd] at this
    · exact absurd h23.1 hne

/-! ### `StableAt` at a single prime modulus -/

open PrimeSupport in
lemma supported_prime {S : Set ℕ} {p : ℕ} (pp : p.Prime) (hp : p ∈ S) : Supported S p :=
  ⟨pp.pos, fun q hq hqp => by rwa [(Nat.prime_dvd_prime_iff_eq hq pp).1 hqp]⟩

open PrimeSupport in
lemma stable_closed {S : Set ℕ} {d : ℕ} (hd : d.Prime) (h5 : 5 ≤ d) (hst : StableAt S d) :
    Closed d (fun x => x % d ≠ 0 ∧ ∃ y, Supported S y ∧ y % d = x % d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [Nat.mod_eq_of_lt (by omega)]; norm_num, 1, ⟨by norm_num, ?_⟩, rfl⟩
    intro p pp hp1
    exact absurd (Nat.dvd_one.1 hp1) pp.ne_one
  · rintro a b ⟨ha0, ya, hya, ea⟩ ⟨hb0, yb, hyb, eb⟩
    refine ⟨?_, ya * yb, ⟨Nat.mul_pos hya.1 hyb.1, ?_⟩, ?_⟩
    · intro h0
      rcases (Nat.Prime.dvd_mul hd).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · exact ha0 (Nat.mod_eq_zero_of_dvd h)
      · exact hb0 (Nat.mod_eq_zero_of_dvd h)
    · intro p pp hp
      rcases (Nat.Prime.dvd_mul pp).1 hp with h | h
      · exact hya.2 p pp h
      · exact hyb.2 p pp h
    · rw [Nat.mul_mod, ea, eb, ← Nat.mul_mod]
  · intro a
    show (a % d ≠ 0 ∧ ∃ y, Supported S y ∧ y % d = a % d) ↔
      (a % d % d ≠ 0 ∧ ∃ y, Supported S y ∧ y % d = a % d % d)
    rw [Nat.mod_mod]
  · rintro ⟨h0, _⟩
    exact h0 (Nat.zero_mod d)
  · rintro x p hx hxd ⟨_, y, hy, ey⟩ pp hpx
    rw [Nat.mod_eq_of_lt hxd] at ey
    have hsx : Supported S x := by
      have := hst y hy (by rw [ey]; omega)
      rwa [ey] at this
    have hpS : p ∈ S := hsx.2 p pp hpx
    have hpd : p < d := lt_of_le_of_lt (Nat.le_of_dvd hx hpx) hxd
    refine ⟨by rw [Nat.mod_eq_of_lt hpd]; exact pp.pos.ne', p, supported_prime pp hpS, rfl⟩

open PrimeSupport in
theorem singleModulus : SingleModulus := by
  refine ⟨?_, ?_⟩
  · intro S d hd h5 h2 h3 hst
    have hc := stable_closed hd h5 hst
    have hM : ∀ p, p.Prime → p < d → p ∈ S →
        (p % d ≠ 0 ∧ ∃ y, Supported S y ∧ y % d = p % d) := by
      intro p pp hpd hpS
      exact ⟨by rw [Nat.mod_eq_of_lt hpd]; exact pp.pos.ne', p, supported_prime pp hpS, rfl⟩
    have hback : ∀ p, p.Prime → p < d →
        (p % d ≠ 0 ∧ ∃ y, Supported S y ∧ y % d = p % d) → p ∈ S := by
      rintro p pp hpd ⟨_, y, hy, ey⟩
      rw [Nat.mod_eq_of_lt hpd] at ey
      have := hst y hy (by rw [ey]; exact pp.pos.ne')
      rw [ey] at this
      exact this.2 p pp dvd_rfl
    rcases core hd hc (hM 2 Nat.prime_two (by omega) h2) (hM 3 Nat.prime_three (by omega) h3)
      with hall | ⟨rfl, h23⟩
    · left
      intro p pp hpd
      exact hback p pp hpd (hall p pp.pos hpd)
    · right
      refine ⟨rfl, ?_⟩
      intro p pp hp23
      constructor
      · intro hpS
        have := (h23 p).1 (hM p pp hp23 hpS)
        rw [Nat.mod_eq_of_lt hp23, mem_squares23] at this
        exact sq_primes p hp23 pp this
      · intro hp
        apply hback p pp hp23
        apply (h23 p).2
        rw [Nat.mod_eq_of_lt hp23, mem_squares23]
        rcases hp with rfl | rfl | rfl <;> decide
  · -- {2, 3, 13} is stable at 23
    have hmem : ∀ p : ℕ, p ∈ ({2, 3, 13} : Set ℕ) ↔ (p = 2 ∨ p = 3 ∨ p = 13) := by
      intro p; simp
    have key : ∀ x : ℕ, Supported ({2, 3, 13} : Set ℕ) x → x % 23 ∈ squaresList := by
      intro x
      induction x using Nat.strong_induction_on with
      | _ x ih =>
        intro hx
        rcases Nat.lt_or_ge x 2 with hx2 | hx2
        · have : x = 1 := by have := hx.1; omega
          subst this; decide
        · obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
          obtain ⟨k, rfl⟩ := pd
          have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hx.1 (by simp))
          have hpS := (hmem p).1 (hx.2 p pp (dvd_mul_right _ _))
          have hksup : Supported ({2, 3, 13} : Set ℕ) k :=
            ⟨hk, fun q hq hqk => hx.2 q hq (Dvd.dvd.mul_left hqk p)⟩
          have hkk := ih k (by nlinarith [pp.two_le]) hksup
          have hpp : p % 23 ∈ squaresList := by
            rcases hpS with rfl | rfl | rfl <;> decide
          rw [Nat.mul_mod]
          exact sq_mul _ hpp _ hkk
    intro x hx hx0
    have hsq := key x hx
    refine ⟨Nat.pos_of_ne_zero hx0, ?_⟩
    intro p pp hpx
    have hlt := (sq_lt _ hsq).2
    have hp23 : p < 23 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hpx) hlt
    exact (hmem p).2 (sq_factor _ hsq p hp23 pp hpx).2

end PrimeSupport
