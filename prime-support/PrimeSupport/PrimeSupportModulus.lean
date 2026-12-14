import PrimeSupport.PrimeSupportLocal

namespace PrimeSupport

variable {n d p q : ℕ}

def primesOf (n : ℕ) : Set ℕ := {a | Nat.Prime a ∧ a ∣ n}

theorem descent (hn : 0 < n) (H : StableAt (primesOf n) n) (hd : d ∣ n) :
    StableAt (primesOf n) d := by
  obtain ⟨c, rfl⟩ := hd
  have hc := Nat.pos_of_mul_pos_left hn
  have sc : Supported (primesOf (d*c)) c :=
    ⟨hc, fun _ ha ad => ⟨ha, dvd_mul_of_dvd_right ad d⟩⟩
  intro x sx ne
  have he : c*x % (d*c) = c*(x%d) := by rw [mul_comm d, Nat.mul_mod_mul_left]
  have ss := H _ (sc.mul sx) (by rw [he]; exact Nat.mul_ne_zero hc.ne' ne)
  rw [he] at ss
  exact ⟨Nat.pos_of_ne_zero ne, fun a ha h => ss.2 a ha (dvd_mul_of_dvd_right h _)⟩

theorem local_of_stable (hn : 0 < n) (H : StableAt (primesOf n) n) :
    LocalTests (primesOf n) := by
  refine ⟨fun _ h => descent hn H h.2, fun h2 p hp lt => descent hn H ?_⟩
  exact ((Nat.coprime_primes Nat.prime_two hp.1).mpr lt.ne).mul_dvd_of_dvd_of_dvd h2.2 hp.2

theorem finite_alternatives (hn : 0 < n) (H : StableAt (primesOf n) n) :
    (primesOf n).Subsingleton ∨
      ∃ p q : ℕ, p < q ∧ primesOf n = {p,q} ∧ Repunit p q := by
  rcases support_forward (S := primesOf n) (fun _ h => h.1) (local_of_stable hn H) with h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨p,le,hp⟩ := Nat.exists_infinite_primes (n+1)
    have he : p ∈ primesOf n := by rw [h]; exact hp
    have := Nat.le_of_dvd hn he.2
    omega

theorem escape : Escape := by
  intro n hn card
  by_contra! no
  have H : StableAt (primesOf n) n := by
    intro x sx ne
    have pos := Nat.pos_of_ne_zero ne
    exact ⟨pos, fun a ha h => ⟨ha, by
      exact no x sx.1 (fun _ hp hd => (sx.2 _ hp hd).2) pos a ha h⟩⟩
  have sub : ∀ a ∈ n.primeFactors, a ∈ primesOf n := by
    intro a ha
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ha
    exact ⟨hp,hd⟩
  rcases finite_alternatives hn H with h | ⟨p,q,lt,he,_⟩
  · have hu : n.primeFactors.card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => h (sub a ha) (sub b hb)
    omega
  · have hu : n.primeFactors ⊆ ({p,q} : Finset ℕ) := by
      intro a ha
      have := sub a ha
      rw [he] at this
      simpa using this
    have ht := Finset.card_le_card hu
    rw [Finset.card_pair lt.ne] at ht
    omega

theorem pair_no_large_square (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (rep : Repunit p q) (H : StableAt {p,q} (q*q)) : False := by
  obtain ⟨e,f⟩ := rep.congr hp.one_lt
  have e2 : q*q ≡ 1 [MOD p] := by simpa using e.mul e
  have lt := pq.trans_le (Nat.le_mul_of_pos_left q hq.pos)
  obtain ⟨z,sz,_,ez⟩ := inverse_lift H hp (by simp) e2 one_supported (Nat.ModEq.refl _) (hp.one_lt.trans lt)
  have nd : ¬ q ∣ z := by
    intro h
    have h' := dvd_mul_of_dvd_right h p
    rw [ez] at h'
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (Nat.dvd_mul_right q q) (p-1))).mpr h')
  obtain ⟨i,hi⟩ := only_power (p := p) sz (fun a ha ad => by
    change a = p ∨ a = q at ha
    exact ha.resolve_right (fun he => nd (he ▸ ad)))
  have hp2 := hp.two_le
  have hl : q*q ≤ (p-1)*(q*q) := Nat.le_mul_of_pos_left _ (by omega)
  have R : Repunit p (q*q) := by
    refine ⟨i+1, ?_, by rw [← ez, hi, pow_succ']⟩
    by_contra! h
    rw [show i = 0 by omega, pow_zero] at hi
    rw [hi, mul_one] at ez
    omega
  have ee : q*q ≡ q*1 [MOD p*p] := by
    rw [mul_one]
    exact (R.congr hp.one_lt).2.trans f.symm
  have co := (Nat.coprime_primes hp hq).mpr pq.ne
  have he := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_mul_iff_left.mpr ⟨co,co⟩).gcd_eq_one) ee
  have lt' : p+1 < p*p := by nlinarith
  have := (f.symm.trans he).eq_of_lt_of_lt lt' (by omega)
  omega

theorem pair_small_square (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (rep : Repunit p q) (H : StableAt {p,q} (p*p)) : p = 2 ∧ q = 3 := by
  have hp2 := hp.two_le
  have lt : p+1 < p*p := by nlinarith
  have er : q % (p*p) = p+1 := Eq.trans (rep.congr hp.one_lt).2 (Nat.mod_eq_of_lt lt)
  have hs := H q (prime_supported hq (by simp)) (by omega)
  rw [er] at hs
  obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd (by omega : p+1 ≠ 1)
  have he : a = p ∨ a = q := hs.2 a ha ad
  have ne : a ≠ p := by
    intro h; subst a
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl _)).mpr ad)
  have := Nat.le_of_dvd hs.1 ad
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega


theorem pair_modulus (hn : 0 < n) (H : StableAt (primesOf n) n)
    (pq : p < q) (he : primesOf n = {p,q}) (rep : Repunit p q) :
    n = 12 ∨ n = 24 ∨ n = p*q := by
  have sp : p ∈ primesOf n := by rw [he]; simp
  have sq : q ∈ primesOf n := by rw [he]; simp
  have hp := sp.1
  have hq := sq.1
  have hqq : ¬ q*q ∣ n := by
    intro h
    have := descent hn H h
    rw [he] at this
    exact pair_no_large_square hp hq pq rep this
  obtain ⟨k,eq⟩ := ((Nat.coprime_primes hp hq).mpr pq.ne).mul_dvd_of_dvd_of_dvd sp.2 sq.2
  have sk : Supported (primesOf n) k := by
    refine ⟨by rw [eq] at hn; exact Nat.pos_of_mul_pos_left hn, fun a ha h => ⟨ha,?_⟩⟩
    rw [eq]; exact dvd_mul_of_dvd_right h _
  rw [he] at sk
  obtain ⟨i, hi⟩ := only_power (p := p) sk (fun a sa h => by
    change a = p ∨ a = q at sa
    apply sa.resolve_right
    intro e
    subst a
    apply hqq
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_left q p) h)
  rw [hi] at eq
  by_cases iz : i = 0
  · right; right; simpa [iz] using eq
  have hpp : p*p ∣ n := by
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_right p q) (dvd_pow_self p iz)
  have hs := descent hn H hpp
  rw [he] at hs
  obtain ⟨rfl,rfl⟩ := pair_small_square hp hq pq rep hs
  have hi3 : i < 3 := by
    by_contra! h
    have hd : 16 ∣ n := by
      rw [eq]
      exact Nat.mul_dvd_mul (by decide : 2 ∣ 2*3) (pow_dvd_pow 2 h)
    have h16 := descent hn H hd
    rw [he] at h16
    have hw := h16 (3^3) ((prime_supported (by decide : Nat.Prime 3)
      (by simp : 3 ∈ ({2,3} : Set ℕ))).pow 3) (by decide)
    have bad : 11 = 2 ∨ 11 = 3 := hw.2 11 (by decide) (by decide)
    omega
  interval_cases i <;> norm_num at eq ⊢ <;> omega

theorem stable_prime_pow (hp : p.Prime) {k : ℕ} (_hk : 0 < k) :
    StableAt (primesOf (p^k)) (p^k) := by
  intro x sx ne
  obtain ⟨i,rfl⟩ := only_power (p := p) sx (fun a ha _ =>
    (Nat.prime_dvd_prime_iff_eq ha.1 hp).mp (ha.1.dvd_of_dvd_pow ha.2))
  have hi : i < k := lt_of_not_ge (fun h => ne (Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ h)))
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt hi)]
  exact sx

private def residues : Finset ℕ := {0,1,2,3,4,6,8,9,12,16,18}

private theorem stable24 : StableAt {2,3} 24 := by
  have step : ∀ a : Fin 24, a.val ∈ residues →
      (2*a.val)%24 ∈ residues ∧ (3*a.val)%24 ∈ residues := by decide
  have inSet : ∀ x, Supported {2,3} x → x % 24 ∈ residues := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro sx
      by_cases h : x = 1
      · subst x; decide
      obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨y, rfl⟩ := ad
      have sy : Supported {2,3} y :=
        ⟨Nat.pos_of_mul_pos_left sx.1, fun b hb h => sx.2 b hb (dvd_mul_of_dvd_right h a)⟩
      have hy := ih y (by simpa using Nat.mul_lt_mul_of_pos_right ha.one_lt sy.1) sy
      obtain ⟨h2,h3⟩ := step ⟨y%24,Nat.mod_lt _ (by decide)⟩ hy
      change 2*(y%24)%24 ∈ residues at h2
      change 3*(y%24)%24 ∈ residues at h3
      rw [Nat.mul_mod_mod] at h2 h3
      have he : a = 2 ∨ a = 3 := sx.2 a ha (Nat.dvd_mul_right a y)
      rcases he with rfl | rfl <;> assumption
  have fac : ∀ a : Fin 24, a.val ∈ residues → a.val ≠ 0 →
      a.val ∣ 2^4*3^2 := by decide
  intro x sx ne
  refine ⟨Nat.pos_of_ne_zero ne, fun a ha h => ?_⟩
  have sub := fac ⟨x%24, Nat.mod_lt _ (by decide)⟩ (inSet x sx) ne
  rcases ha.dvd_mul.mp (dvd_trans h sub) with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp (ha.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq ha (by decide : Nat.Prime 3)).mp (ha.dvd_of_dvd_pow h3))

theorem primesOf_pair (hp : p.Prime) (hq : q.Prime) : primesOf (p*q) = {p,q} := by
  ext a
  change (a.Prime ∧ a ∣ p*q) ↔ a = p ∨ a = q
  constructor
  · rintro ⟨ha,h⟩
    rwa [ha.dvd_mul, Nat.prime_dvd_prime_iff_eq ha hp, Nat.prime_dvd_prime_iff_eq ha hq] at h
  · rintro (rfl|rfl)
    · exact ⟨hp,Nat.dvd_mul_right ..⟩
    · exact ⟨hq,Nat.dvd_mul_left ..⟩

theorem modulusClassification : ModulusClassification := by
  intro n hn
  change StableAt (primesOf n) n ↔ _
  constructor
  · intro H
    rcases finite_alternatives hn H with h | ⟨p,q,pq,he,rep⟩
    · by_cases e : n = 1
      · exact .inl e
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd e
      have eq := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) hn.ne'
        (fun {_} ha hd => h ⟨ha,hd⟩ ⟨hp,hpn⟩)
      refine .inr (.inl ((isPrimePow_nat_iff _).mpr ⟨p,_,hp,?_,eq.symm⟩))
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, pow_zero] at eq
      contradiction
    · have sp : p ∈ primesOf n := by rw [he]; simp
      have sq : q ∈ primesOf n := by rw [he]; simp
      rcases pair_modulus hn H pq he rep with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr ⟨p,q,sp.1,sq.1,pq,h,rep⟩)))
  · have h24 : primesOf 24 = {2,3} := by
      ext a
      change (a.Prime ∧ a ∣ 24) ↔ a = 2 ∨ a = 3
      constructor
      · rintro ⟨ha,h⟩
        change a ∣ 2^3*3 at h
        exact (ha.dvd_mul.mp h).imp (fun h2 =>
          (Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp (ha.dvd_of_dvd_pow h2))
          ((Nat.prime_dvd_prime_iff_eq ha (by decide : Nat.Prime 3)).mp)
      · rintro (rfl|rfl) <;> decide
    have st : StableAt (primesOf 24) 24 := h24.symm ▸ stable24
    rintro (rfl|pp|rfl|rfl|⟨p,q,hp,hq,pq,rfl,rep⟩)
    · exact fun _ _ ne => (ne (Nat.mod_one _)).elim
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
      exact stable_prime_pow hp hk
    · have hs := descent (by decide) st (by decide : 12 ∣ 24)
      have he : primesOf 12 = primesOf 24 := by
        ext a
        change (a.Prime ∧ a ∣ 12) ↔ a.Prime ∧ a ∣ 24
        refine ⟨fun h => ⟨h.1,dvd_trans h.2 (by decide)⟩, fun h => ⟨h.1,?_⟩⟩
        exact (h.1.dvd_mul.mp (show a ∣ 12*2 from h.2)).elim id
          (fun h2 => dvd_trans h2 (by decide))
      rwa [he]
    · exact st
    · rw [primesOf_pair hp hq]
      exact (pair_stable hp hq pq rep).2.2

end PrimeSupport
