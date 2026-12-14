import PrimeSupport.PrimeSupportPrimeTestsStatements
import PrimeSupport.PrimeSupportOneModulus
import PrimeSupport.PrimeSupportLocal

/-! Proof of `PrimeTestsClassification`. The three lemmas `least_congrP`, `exceptionalP` and
`first_threeP` are the lemmas `least_congr`, `exceptional` and `first_three`
(`PrimeSupport/PrimeSupportLocal.lean`) with the hypothesis weakened from `LocalTests S` to `PrimeTests S`;
their proofs never used the doubled moduli. The step from 2, 3, 5 to an initial segment is
`singleModulus`. -/

namespace PrimeSupport

open PrimeSupport

variable {S : Set ℕ} {d p q r x y : ℕ}

theorem least_congrP (H : PrimeTests S) (hp : p.Prime) (sp : p ∈ S)
    (hmin : ∀ a ∈ S, p ≤ a) (hq : q.Prime) (sq : q ∈ S) (lt : p < q) :
    q ≡ 1 [MOD p] := by
  have h := (H p sp).reduce (prime_supported hq sq)
    (fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  exact (Nat.mod_modEq q p).symm.trans (small_one hmin h (Nat.mod_lt q hp.pos) ▸
    Nat.ModEq.refl _ : q % p ≡ 1 [MOD p])

theorem exceptionalP (H : PrimeTests S) (hp : p.Prime) (sp : p ∈ S)
    (hq : q.Prime) (sq : q ∈ S) (hr : r.Prime) (sr : r ∈ S)
    (pq : p < q) (qr : q < r) (qe : q ≡ 1 [MOD p])
    (below : ∀ a ∈ S, a < q → a = p) (hd : q ∣ (p-1)*r+1) :
    p = 2 ∧ q = 3 := by
  let w := r % q
  have hwq : w < q := Nat.mod_lt _ hq.pos
  have sw : Supported S w := (H q sq).reduce (prime_supported hr sr)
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
  have su : Supported S (w-1) := hrem ▸ (H q sq) _ ((prime_supported hp sp).mul sw) (by omega)
  have he : w-1 = 1 := by
    by_contra hn
    obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd hn
    have ha' := below a (su.2 a ha had) ((Nat.le_of_dvd su.1 had).trans_lt (by omega))
    subst a
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right had).mpr (by rwa [Nat.sub_add_cancel hw]))
  have hl := Nat.le_of_dvd hw pw
  rw [show w = 2 by omega] at hc
  omega

theorem first_threeP (H : PrimeTests S) (hp : p.Prime) (sp : p ∈ S)
    (hq : q.Prime) (sq : q ∈ S) (hr : r.Prime) (sr : r ∈ S)
    (pq : p < q) (qr : q < r) (hmin : ∀ a ∈ S, p ≤ a)
    (below : ∀ a ∈ S, a < r → a = p ∨ a = q) :
    p = 2 ∧ q = 3 ∧ r = 5 := by
  have qe := least_congrP H hp sp hmin hq sq pq
  have re := least_congrP H hp sp hmin hr sr (pq.trans qr)
  have hp2 := hp.two_le
  have pure : ∀ y, Supported S y → y < r → y ≡ 1 [MOD p] →
      ¬ q ∣ (p-1)*r+y → ∃ z, z < r ∧ p*z = (p-1)*r+y ∧ ∃ i : ℕ, z = p^i := by
    intro y sy hy ey hn
    obtain ⟨z, sz, zl, ez⟩ := inverse_lift (H r sr) hp sp re sy ey hy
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
  obtain ⟨rfl, rfl⟩ := exceptionalP H hp sp hq sq hr sr pq qr qe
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

theorem primeTests_forward (hS : ∀ a ∈ S, Nat.Prime a) (H : PrimeTests S) :
    S.Subsingleton ∨ (∃ p q : ℕ, p < q ∧ S = {p,q} ∧ Repunit p q) ∨
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q < p → q ∈ S) := by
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
        obtain ⟨e,f,g⟩ := first_threeP H hp sp hq sq (hS r sr) sr pq qr hm hb
        rw [e] at sp
        rw [f] at sq
        rw [g] at sr
        refine .inr (.inr ?_)
        intro s ss t ht hts
        have hsp := hS s ss
        rcases Nat.lt_or_ge s 5 with hs5 | hs5
        · have ht2 := ht.two_le
          have : t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases this with rfl | rfl | rfl
          · exact sp
          · exact sq
          · exact absurd ht (by norm_num)
        · rcases singleModulus.1 S s hsp hs5 sp sq (H s ss) with hall | ⟨rfl, h23⟩
          · exact hall t ht hts
          · have := (h23 5 (by norm_num) (by norm_num)).1 sr
            omega
      · refine .inr (.inl ⟨p,q,pq,?_,repunit_of_inverse (H q sq) hp sp
          (least_congrP H hp sp hm hq sq pq) pq ?_⟩)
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

theorem primeTestsClassification : PrimeTestsClassification := by
  intro S hS
  constructor
  · exact primeTests_forward hS
  · rintro (h | h | h)
    · exact ((supportClassification S hS).2 (Or.inl h)).1
    · exact ((supportClassification S hS).2 (Or.inr (Or.inl h))).1
    · intro p sp x hx hx0
      have hp := hS p sp
      refine ⟨Nat.pos_of_ne_zero hx0, ?_⟩
      intro t ht htx
      exact h p sp t ht
        (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) htx) (Nat.mod_lt _ hp.pos))

end PrimeSupport
