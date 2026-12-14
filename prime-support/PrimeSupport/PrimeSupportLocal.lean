import PrimeSupport.PrimeSupportStatements

namespace PrimeSupport

variable {S : Set ℕ} {d p q r x y : ℕ}

theorem prime_supported (hp : p.Prime) (hs : p ∈ S) : Supported S p := by
  refine ⟨hp.pos, fun a ha h => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]

theorem Supported.mul (hx : Supported S x) (hy : Supported S y) : Supported S (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, fun a ha h => ?_⟩
  exact (ha.dvd_mul.mp h).elim (hx.2 a ha) (hy.2 a ha)

theorem Supported.pow (hx : Supported S x) (k : ℕ) : Supported S (x^k) :=
  ⟨pow_pos hx.1 _, fun a ha h => hx.2 a ha (ha.dvd_of_dvd_pow h)⟩

theorem one_supported : Supported S 1 := ⟨by decide, fun _ ha h => (ha.not_dvd_one h).elim⟩

/-- A nonzero fractional residue can be tested without computing an inverse. -/
theorem StableAt.fraction (H : StableAt S d) (hx : Supported S x) (hy : Supported S y)
    (hc : x.Coprime d) {z : ℕ} (hz : 0 < z) (hlt : z < d)
    (he : x * z ≡ y [MOD d]) : Supported S z := by
  have hφ := Nat.totient_pos.mpr (show 0 < d by omega)
  let a := x ^ (d.totient - 1)
  have hax : a * x ≡ 1 [MOD d] := by
    unfold a
    rw [← pow_succ, Nat.sub_add_cancel hφ]
    exact Nat.ModEq.pow_totient hc
  have hm : a * y ≡ z [MOD d] := calc
    a * y ≡ a * (x * z) [MOD d] := he.symm.mul_left a
    _ = a * x * z := (mul_assoc ..).symm
    _ ≡ 1 * z [MOD d] := hax.mul_right z
    _ = z := one_mul _
  have eq : a * y % d = z := Eq.trans hm (Nat.mod_eq_of_lt hlt)
  rw [← eq]
  exact H _ ((hx.pow _).mul hy) (by omega)

theorem StableAt.reduce (H : StableAt S d) (hx : Supported S x) (hn : ¬ d ∣ x) :
    Supported S (x % d) := H x hx (fun h => hn (Nat.dvd_of_mod_eq_zero h))

theorem small_one (hmin : ∀ a ∈ S, p ≤ a) (hx : Supported S x) (hlt : x < p) :
    x = 1 := by
  by_contra h
  obtain ⟨a, ha, hd⟩ := Nat.exists_prime_and_dvd h
  exact (not_le.mpr hlt) ((hmin a (hx.2 a ha hd)).trans (Nat.le_of_dvd hx.1 hd))

theorem only_power (hx : Supported S x) (h : ∀ a ∈ S, a ∣ x → a = p) :
    ∃ i : ℕ, x = p^i :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hx.1.ne'
    (fun {a} ha hd => h a (hx.2 a ha hd) hd)⟩

theorem least_congr (H : LocalTests S) (hp : p.Prime) (sp : p ∈ S)
    (hmin : ∀ a ∈ S, p ≤ a) (hq : q.Prime) (sq : q ∈ S) (lt : p < q) :
    q ≡ 1 [MOD p] := by
  have h := (H.1 p sp).reduce (prime_supported hq sq)
    (fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  exact (Nat.mod_modEq q p).symm.trans (small_one hmin h (Nat.mod_lt q hp.pos) ▸
    Nat.ModEq.refl _ : q % p ≡ 1 [MOD p])

/-- When d and y are both one modulo p, the numerator of the reduced
fraction y/p is explicitly (p-1)d+y. -/
theorem inverse_lift (H : StableAt S d) (hp : p.Prime) (sp : p ∈ S)
    (hd : d ≡ 1 [MOD p]) (hy : Supported S y) (he : y ≡ 1 [MOD p]) (lt : y < d) :
    ∃ z, Supported S z ∧ z < d ∧ p * z = (p-1)*d + y := by
  have hpd : ¬ p ∣ d := fun h => hp.not_dvd_one ((hd.dvd_iff (dvd_refl _)).mp h)
  have eq : (p-1)*d + y ≡ (p-1)*1 + 1 [MOD p] := (hd.mul_left _).add he
  rw [mul_one, Nat.sub_add_cancel hp.pos] at eq
  obtain ⟨z, hz⟩ := (eq.dvd_iff (dvd_refl p)).mpr (dvd_refl _)
  have hpos := hy.1
  have hz0 : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hz; omega
  have hlt : z < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    have ht : (p-1)*d + d = p*d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
    omega
  refine ⟨z, H.fraction (prime_supported hp sp) hy (hp.coprime_iff_not_dvd.mpr hpd)
    hz0 hlt ?_, hlt, hz.symm⟩
  rw [← hz, mul_comm (p-1)]
  exact Nat.ModEq.modulus_mul_add

theorem gap (hp : 1 < p) {a b : ℕ} (ha : ∃ i : ℕ, a = p^i)
    (hb : ∃ i : ℕ, b = p^i) (hlt : a < b) : p*a ≤ b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (show i < j by
    by_contra! h; exact (not_le.mpr hlt) (Nat.pow_le_pow_right (by omega) h))


/-- The exceptional divisibility in the first inverse lift forces 2 and 3. -/
theorem exceptional (H : LocalTests S) (hp : p.Prime) (sp : p ∈ S)
    (hq : q.Prime) (sq : q ∈ S) (hr : r.Prime) (sr : r ∈ S)
    (pq : p < q) (qr : q < r) (qe : q ≡ 1 [MOD p])
    (below : ∀ a ∈ S, a < q → a = p) (hd : q ∣ (p-1)*r+1) :
    p = 2 ∧ q = 3 := by
  let w := r % q
  have hwq : w < q := Nat.mod_lt _ hq.pos
  have sw : Supported S w := (H.1 q sq).reduce (prime_supported hr sr)
    (fun h => qr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))
  have hw := sw.1
  have hwdiv : q ∣ (p-1)*w+1 :=
    ((((Nat.mod_modEq r q).mul_left (p-1)).add_right 1).dvd_iff (dvd_refl q)).mpr hd
  have hp2 := hp.two_le
  have wne : w ≠ 1 := by
    intro he
    rw [he, mul_one, Nat.sub_add_cancel hp.pos] at hwdiv
    exact Nat.not_dvd_of_pos_of_lt hp.pos pq hwdiv
  have pw : p ∣ w := by
    obtain ⟨a, ha, h⟩ := Nat.exists_prime_and_dvd wne
    rwa [← below a (sw.2 a ha h) ((Nat.le_of_dvd hw h).trans_lt hwq)]
  obtain ⟨c, hc⟩ := hwdiv
  have hcsmall : c < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have lt := Nat.mul_lt_mul_of_pos_left hwq (show 0 < p-1 by omega)
    have he : (p-1)*q + q = q*p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos, mul_comm]
    omega
  have ec : c ≡ 1 [MOD p] := calc
    c = 1*c := (one_mul _).symm
    _ ≡ q*c [MOD p] := qe.symm.mul_right _
    _ = (p-1)*w+1 := hc.symm
    _ ≡ (p-1)*0+1 [MOD p] := (pw.modEq_zero_nat.mul_left _).add_right _
    _ = 1 := by simp
  rw [ec.eq_of_lt_of_lt hcsmall hp.one_lt, mul_one] at hc
  have hrem : p*w % q = w-1 := by
    have hmul : (p-1)*w+w = p*w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
    rw [show p*w = w-1+q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have su : Supported S (w-1) := hrem ▸ (H.1 q sq) _ ((prime_supported hp sp).mul sw) (by omega)
  have he : w-1 = 1 := by
    by_contra hn
    obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd hn
    have ha' := below a (su.2 a ha had) ((Nat.le_of_dvd su.1 had).trans_lt (by omega))
    subst a
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right had).mpr (by rwa [Nat.sub_add_cancel hw]))
  have hl := Nat.le_of_dvd hw pw
  rw [show w = 2 by omega] at hc
  omega

/-- The third member of a prime support has two competing inverse lifts. -/
theorem first_three (H : LocalTests S) (hp : p.Prime) (sp : p ∈ S)
    (hq : q.Prime) (sq : q ∈ S) (hr : r.Prime) (sr : r ∈ S)
    (pq : p < q) (qr : q < r) (hmin : ∀ a ∈ S, p ≤ a)
    (below : ∀ a ∈ S, a < r → a = p ∨ a = q) :
    p = 2 ∧ q = 3 ∧ r = 5 := by
  have qe := least_congr H hp sp hmin hq sq pq
  have re := least_congr H hp sp hmin hr sr (pq.trans qr)
  have hp2 := hp.two_le
  have pure : ∀ y, Supported S y → y < r → y ≡ 1 [MOD p] →
      ¬ q ∣ (p-1)*r+y → ∃ z, z < r ∧ p*z = (p-1)*r+y ∧ ∃ i : ℕ, z = p^i := by
    intro y sy hy ey hn
    obtain ⟨z, sz, zl, ez⟩ := inverse_lift (H.1 r sr) hp sp re sy ey hy
    refine ⟨z,zl,ez,only_power sz ?_⟩
    intro a sa h
    apply (below a sa ((Nat.le_of_dvd sz.1 h).trans_lt zl)).resolve_right
    intro hq'
    subst a
    exact False.elim (hn (by rw [← ez]; exact dvd_mul_of_dvd_right (by assumption) _))
  have nd : ¬ q ∣ (p-1)*r := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact qr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  obtain ⟨v,vl,ev,pv⟩ := pure q (prime_supported hq sq) qr qe
    (fun h => nd ((Nat.dvd_add_iff_left (dvd_refl _)).mpr h))
  have hbound : r ≤ (p-1)*r := Nat.le_mul_of_pos_left _ (by omega)
  have hd : q ∣ (p-1)*r+1 := by
    by_contra hn
    obtain ⟨z,zl,ez,pz⟩ := pure 1 one_supported (by omega) (Nat.ModEq.refl _) hn
    have lt : z < v := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
    have := gap hp.one_lt pz pv lt
    omega
  obtain ⟨rfl, rfl⟩ := exceptional H hp sp hq sq hr sr pq qr qe
    (fun a sa h => (below a sa (h.trans qr)).resolve_right h.ne) hd
  norm_num at ev hd
  have small : r ≤ 9 := by
    by_contra! ht
    obtain ⟨w,wl,ew,pw⟩ := pure (3^2) ((prime_supported hq sq).pow 2) (by omega)
      (by decide) (fun h => nd ((Nat.dvd_add_iff_left (by decide : 3 ∣ 3^2)).mpr h))
    norm_num at ew
    have := gap hp.one_lt pv pw (by omega)
    omega
  have := hr.eq_two_or_odd
  exact ⟨rfl,rfl,by omega⟩


/-- Three initial primes suffice for propagation. At modulus 2p, choose
an odd b near p/2. The small odd number 2p-3b represents -3b, so
the negative of any small odd residue can be reached by division. -/
theorem propagate (H : LocalTests S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∈ S := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro hl
    have lo := hl.eq_two_or_odd
    have l2 := hl.two_le
    by_cases le : ℓ ≤ 5
    · obtain rfl | rfl | rfl : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 := by omega
      · exact h2
      · exact h3
      · exact h5
    obtain ⟨p,hp,pa,pb⟩ := Nat.exists_prime_lt_and_le_two_mul (ℓ/2) (by omega)
    have po := hp.eq_two_or_odd
    have pl : p < ℓ := by omega
    have sp := ih _ pl hp
    have small : ∀ z, 0 < z → z < ℓ → Supported S z := by
      intro z hz hz'
      exact ⟨hz, fun a ha h => ih a ((Nat.le_of_dvd hz h).trans_lt hz') ha⟩
    obtain ⟨b,hb,hb',hbodd,ba,bb⟩ :
        ∃ b : ℕ, 0 < b ∧ b < p ∧ b % 2 = 1 ∧ p < 3*b ∧ 3*b < 2*p := by
      by_cases h : (p/2)%2 = 1
      · exact ⟨p/2,by omega⟩
      · exact ⟨p/2+1,by omega⟩
    let c := 2*p-3*b
    let t := 2*p-ℓ
    have c0 : 0 < c := by unfold c; omega
    have cp : c < p := by unfold c; omega
    have co : Odd c := by unfold c; exact ⟨(2*p-3*b)/2,by omega⟩
    have cc : c.Coprime (2*p) := Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_two_right.mpr co, (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt c0 cp)).symm⟩
    have sc := small c c0 (cp.trans pl)
    have st := small t (by unfold t; omega) (by unfold t; omega)
    have sb := (small 3 (by decide) (by omega)).mul (small b hb (hb'.trans pl))
    have he : c * ℓ ≡ 3*b*t [MOD 2*p] := by
      apply Nat.ModEq.add_right_cancel' (3*b*ℓ)
      rw [← add_mul, ← mul_add, show c+3*b = 2*p by unfold c; omega,
        show t+ℓ = 2*p by unfold t; omega]
      exact (dvd_mul_right _ _).modEq_zero_nat.trans (dvd_mul_left _ _).zero_modEq_nat
    exact ((H.2 h2 p sp (by omega)).fraction sc (sb.mul st) cc hl.pos (by omega) he).2
      ℓ hl (dvd_refl _)

theorem repunit_of_inverse (H : StableAt S d) (hp : p.Prime) (sp : p ∈ S)
    (hd : d ≡ 1 [MOD p]) (pd : p < d)
    (pure : ∀ z, Supported S z → z < d → ∃ i : ℕ, z = p^i) : Repunit p d := by
  have hp2 := hp.two_le
  obtain ⟨z,sz,zl,ez⟩ := inverse_lift H hp sp hd one_supported (Nat.ModEq.refl _) (by omega)
  obtain ⟨i,hi⟩ := pure z sz zl
  have hl : d ≤ (p-1)*d := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨i+1, ?_, by rw [← ez, hi, pow_succ']⟩
  by_contra! h
  rw [show i = 0 by omega, pow_zero] at hi
  rw [hi, mul_one] at ez
  omega

theorem support_forward (hS : ∀ a ∈ S, Nat.Prime a) (H : LocalTests S) :
    S.Subsingleton ∨ (∃ p q : ℕ, p < q ∧ S = {p,q} ∧ Repunit p q) ∨ S = {p | Nat.Prime p} := by
  classical
  by_cases h : ∃ a, a ∈ S
  · let p := Nat.find h
    have sp : p ∈ S := Nat.find_spec h
    have hp := hS p sp
    have hm : ∀ a ∈ S, p ≤ a := fun _ ha => Nat.find_min' h ha
    by_cases k : ∃ a ∈ S, p < a
    · let q := Nat.find k
      obtain ⟨sq,pq⟩ : q ∈ S ∧ p < q := Nat.find_spec k
      have hq := hS q sq
      have hk : ∀ a ∈ S, a < q → a = p := by
        intro a sa lt
        have := hm a sa
        by_contra ne
        exact (not_le.mpr lt) (Nat.find_min' k ⟨sa, by omega⟩)
      by_cases m : ∃ a ∈ S, q < a
      · let r := Nat.find m
        obtain ⟨sr,qr⟩ : r ∈ S ∧ q < r := Nat.find_spec m
        have hb : ∀ a ∈ S, a < r → a = p ∨ a = q := by
          intro a sa lt
          obtain l | e | g := lt_trichotomy a q
          · exact .inl (hk a sa l)
          · exact .inr e
          · exact ((not_le.mpr lt) (Nat.find_min' m ⟨sa,g⟩)).elim
        obtain ⟨e,f,g⟩ := first_three H hp sp hq sq (hS r sr) sr pq qr hm hb
        rw [e] at sp
        rw [f] at sq
        rw [g] at sr
        exact .inr (.inr (Set.ext fun a => ⟨hS a, propagate H sp sq sr a⟩))
      · refine .inr (.inl ⟨p,q,pq,?_,repunit_of_inverse (H.1 q sq) hp sp
          (least_congr H hp sp hm hq sq pq) pq ?_⟩)
        · ext a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro sa
            have le : a ≤ q := le_of_not_gt (fun g => m ⟨a,sa,g⟩)
            exact le.eq_or_lt.elim Or.inr (fun l => .inl (hk a sa l))
          · rintro (rfl | rfl) <;> assumption
        · intro z sz zl
          exact only_power sz fun a sa ha => hk a sa ((Nat.le_of_dvd sz.1 ha).trans_lt zl)
    · left
      intro a sa b sb
      have := hm a sa
      have := hm b sb
      push Not at k
      have := k a sa
      have := k b sb
      omega
  · exact .inl (fun {_} sa => (h ⟨_,sa⟩).elim)


theorem Repunit.congr (h : Repunit p q) (hp : 1 < p) :
    q ≡ 1 [MOD p] ∧ q ≡ p+1 [MOD p*p] := by
  obtain ⟨e,he,eq⟩ := h
  have dvd : p*p ∣ p^e := by rw [← pow_two]; exact pow_dvd_pow p he
  have hm : p*q+1 = q+p^e := by
    rw [← eq, ← add_assoc, add_comm q, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega)]
  have en : q ≡ p*q+1 [MOD p*p] := by
    rw [hm]
    simpa only [add_zero] using dvd.zero_modEq_nat.add_left q
  have hq := (en.of_dvd (Nat.dvd_mul_right p p)).trans Nat.ModEq.modulus_mul_add
  exact ⟨hq, en.trans (by simpa only [mul_one] using (hq.mul_left' p).add_right 1)⟩

theorem Repunit.power (h : Repunit p q) (hp : 1 < p) (lt : p < q) (k : ℕ) :
    ∃ i : ℕ, p^k % q = p^i := by
  obtain ⟨e,he,eq⟩ := h
  have heq : p^e ≡ 1 [MOD q] := by
    rw [← eq, mul_comm]; exact Nat.ModEq.modulus_mul_add
  have small : p^(e-1) < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
    have aux : (p-1)*q+q = p*q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have rem := Nat.mod_lt k (show e > 0 by omega)
  have sm : p^(k%e) < q := (Nat.pow_le_pow_right (by omega : 0 < p)
    (show k%e ≤ e-1 by omega)).trans_lt small
  have hm := (heq.pow (k/e)).mul_left (p^(k%e))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hm
  exact ⟨_, Eq.trans hm (Nat.mod_eq_of_lt sm)⟩

/-- Combine the two local tests when every supported nonunit is
divisible by one of the two factors. -/
theorem stable_product (hp : 1 < p) (hq : 1 < q)
    (hp' : Supported S p) (hq' : Supported S q)
    (cover : ∀ a ∈ S, a = p ∨ a = q) (P : StableAt S p) (Q : StableAt S q) :
    StableAt S (p*q) := by
  intro x sx ne
  by_cases h : x = 1
  · rw [h, Nat.mod_eq_of_lt (one_lt_mul_of_lt_of_le hp hq.le)]
    exact one_supported
  obtain ⟨a,ha,ax⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨y,rfl⟩ := ax
  have sy : Supported S y :=
    ⟨Nat.pos_of_mul_pos_left sx.1, fun b hb by' => sx.2 b hb (dvd_mul_of_dvd_right by' _)⟩
  obtain rfl | rfl := cover a (sx.2 a ha (Nat.dvd_mul_right a y))
  · rw [Nat.mul_mod_mul_left] at ne ⊢
    exact hp'.mul (Q y sy (fun h => ne (by rw [h,mul_zero])))
  · rw [mul_comm p, Nat.mul_mod_mul_left] at ne ⊢
    exact hq'.mul (P y sy (fun h => ne (by rw [h,mul_zero])))

theorem pair_stable (hp : p.Prime) (hq : q.Prime) (pq : p < q) (rep : Repunit p q) :
    StableAt {p,q} p ∧ StableAt {p,q} q ∧ StableAt {p,q} (p*q) := by
  have sp : Supported {p,q} p := prime_supported hp (by simp)
  have sq : Supported {p,q} q := prime_supported hq (by simp)
  have P : StableAt {p,q} p := by
    intro x sx ne
    obtain ⟨i,rfl⟩ := only_power (p := q) sx (fun a sa ad => by
      rcases Set.mem_insert_iff.mp sa with rfl | e
      · exact (ne (Nat.mod_eq_zero_of_dvd ad)).elim
      · exact e)
    have h := (rep.congr hp.one_lt).1.pow i
    rw [one_pow] at h
    rw [show q^i % p = 1 from Eq.trans h (Nat.mod_eq_of_lt hp.one_lt)]
    exact one_supported
  have Q : StableAt {p,q} q := by
    intro x sx ne
    obtain ⟨i,rfl⟩ := only_power (p := p) sx (fun a sa ad => by
      rcases Set.mem_insert_iff.mp sa with e | e
      · exact e
      · exact (ne (Nat.mod_eq_zero_of_dvd ((Set.mem_singleton_iff.mp e) ▸ ad))).elim)
    obtain ⟨j,ej⟩ := rep.power hp.one_lt pq i
    rw [ej]
    exact sp.pow j
  exact ⟨P,Q,stable_product hp.one_lt hq.one_lt sp sq (fun _ h => h) P Q⟩

theorem supportClassification : SupportClassification := by
  intro S hS
  refine ⟨support_forward hS, ?_⟩
  rintro (single | ⟨p,q,pq,rfl,rep⟩ | rfl)
  · constructor
    · intro p sp x sx ne
      have h : x = 1 := by
        by_contra h
        obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd h
        exact ne (Nat.mod_eq_zero_of_dvd ((single (sx.2 a ha ad) sp) ▸ ad))
      rw [h, Nat.mod_eq_of_lt (hS p sp).one_lt]
      exact one_supported
    · intro h2 p sp lt
      exact (lt.ne (single h2 sp)).elim
  · have hp := hS p (by simp)
    have hq := hS q (by simp)
    obtain ⟨P,Q,PQ⟩ := pair_stable hp hq pq rep
    constructor
    · intro a ha
      rcases (show a = p ∨ a = q from ha) with rfl | rfl <;> assumption
    · intro h2 a ha lt
      have := hp.two_le
      change 2 = p ∨ 2 = q at h2
      change a = p ∨ a = q at ha
      rwa [show 2 = p by omega, show a = q by omega]
  · have all : ∀ d, StableAt {p | Nat.Prime p} d :=
      fun _ _ _ ne => ⟨Nat.pos_of_ne_zero ne, fun _ hp _ => hp⟩
    exact ⟨fun _ _ => all _, fun _ _ _ _ => all _⟩

end PrimeSupport
