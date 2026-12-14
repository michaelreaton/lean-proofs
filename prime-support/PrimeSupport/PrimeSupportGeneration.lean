import PrimeSupport.PrimeSupportGenerationStatements
import PrimeSupport.PrimeSupportLocal

namespace PrimeSupport

variable {S T : Set ℕ} {p q x d : ℕ}

theorem Generated.prime (h : Generated S p) : p.Prime := by
  cases h <;> assumption

/-- Every derivation stays inside each stable prime set containing its seeds. -/
theorem Generated.sound (h : Generated S p) (inc : S ⊆ T) (H : LocalTests T) : p ∈ T := by
  induction h with
  | initial hs _ => exact inc hs
  | single _ hx ne hl hd id ix =>
    exact ((H.1 _ id) _ (prime_supported hx.prime ix) ne).2 _ hl hd
  | double _ _ lt hx ne hl hd i2 ip ix =>
    exact ((H.2 i2 _ ip lt) _ (prime_supported hx.prime ix) ne).2 _ hl hd
  | product _ ha _ hb _ _ _ ne hl hd id ia ib =>
    have sa : Supported T _ := ⟨ha,ia⟩
    exact ((H.1 _ id) _ (sa.mul ⟨hb,ib⟩) ne).2 _ hl hd
  | doubleProduct _ _ lt ha _ hb _ _ _ ne hl hd i2 ip ia ib =>
    have sa : Supported T _ := ⟨ha,ia⟩
    exact ((H.2 i2 _ ip lt) _ (sa.mul ⟨hb,ib⟩) ne).2 _ hl hd

/-- Long products never have to be used as single inputs. Reduce one
prime factor and the cofactor separately, then multiply their residues. -/
theorem bounded_products (hd : 1 < d)
    (single : ∀ p ∈ S, p % d ≠ 0 → Supported S (p%d))
    (prod : ∀ a b, Supported S a → Supported S b → a < d → b < d →
      a*b % d ≠ 0 → Supported S (a*b%d)) : StableAt S d := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro sx ne
    by_cases h : x = 1
    · rw [h,Nat.mod_eq_of_lt hd]; exact one_supported
    obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨b,rfl⟩ := ad
    have sb : Supported S b :=
      ⟨Nat.pos_of_mul_pos_left sx.1, fun ℓ hl h => sx.2 ℓ hl (dvd_mul_of_dvd_right h _)⟩
    rw [Nat.mul_mod] at ne ⊢
    have s1 := single a (sx.2 a ha (Nat.dvd_mul_right a b)) (fun e => ne (by simp [e]))
    have s2 := ih b (by simpa using Nat.mul_lt_mul_of_pos_right ha.one_lt sb.1) sb
      (fun e => ne (by simp [e]))
    exact prod _ _ s1 s2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ne

theorem generated_stable (seed : Set ℕ) : LocalTests {a | Generated seed a} := by
  constructor
  · intro d hd
    change Generated seed d at hd
    apply bounded_products hd.prime.one_lt
    · exact fun _ hx ne => ⟨Nat.pos_of_ne_zero ne,fun _ hl h => .single hd hx ne hl h⟩
    · exact fun _ _ sa sb la lb ne => ⟨Nat.pos_of_ne_zero ne,fun _ hl h =>
        .product hd sa.1 la sb.1 lb sa.2 sb.2 ne hl h⟩
  · intro h2 p hp lt
    apply bounded_products (by omega)
    · exact fun _ hx ne => ⟨Nat.pos_of_ne_zero ne,fun _ hl h => .double h2 hp lt hx ne hl h⟩
    · exact fun _ _ sa sb la lb ne => ⟨Nat.pos_of_ne_zero ne,fun _ hl h =>
        .doubleProduct h2 hp lt sa.1 la sb.1 lb sa.2 sb.2 ne hl h⟩

theorem primeGeneration : PrimeGeneration := by
  intro p q hp hq lt
  constructor
  · intro gen rep
    have tests := (supportClassification {p,q} (by
      intro a ha
      rcases (show a = p ∨ a = q from ha) with rfl | rfl <;> assumption)).mpr
        (.inr (.inl ⟨p,q,lt,rfl,rep⟩))
    obtain ⟨ℓ,le,hl⟩ := Nat.exists_infinite_primes (q+1)
    have h : ℓ = p ∨ ℓ = q := (gen ℓ hl).sound (Set.Subset.refl _) tests
    omega
  · intro nr
    let U : Set ℕ := {a | Generated {p,q} a}
    have sp : p ∈ U := Generated.initial (by simp) hp
    have sq : q ∈ U := Generated.initial (by simp) hq
    have pr : ∀ a ∈ U, Nat.Prime a := fun _ h => Generated.prime h
    rcases (supportClassification U pr).mp (generated_stable _) with h | ⟨a,b,ab,e,rep⟩ | h
    · exact (lt.ne (h sp sq)).elim
    · rw [e] at sp sq
      change p = a ∨ p = b at sp
      change q = a ∨ q = b at sq
      rw [show a = p by omega,show b = q by omega] at rep
      contradiction
    · intro ℓ hl
      change ℓ ∈ U
      rw [h]
      exact hl


/-- The two small multipliers n-4 and (n-2)^2 represent opposite units.
Dividing the target by the first leaves a choice of signs for the last factor. -/
theorem threeFactorCover : ThreeFactorCover := by
  intro n r hn odd hr lt ne
  have no := Nat.odd_iff.mp odd
  let d := n-4
  let a := n-2
  have dc : d.Coprime (2*n) := by
    have c2 : d.Coprime 2 := Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (by unfold d; omega))
    have cn : d.Coprime n := (Nat.coprime_self_sub_left (by omega : 4 ≤ n)).mpr
      (show (2*2).Coprime n from Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_two_left.mpr odd,Nat.coprime_two_left.mpr odd⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨c2,cn⟩
  have opp : a*a+d ≡ 0 [MOD 2*n] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨(n-3)/2,?_⟩
    have e : 2*((n-3)/2)+3 = n := by omega
    unfold a d
    have u : n-2+2 = n := by omega
    have v : n-4+4 = n := by omega
    nlinarith
  let y := d ^ ((2*n).totient-1)*r
  let x := y % (2*n)
  have xl : x < 2*n := Nat.mod_lt _ (by omega)
  have hm : d*x ≡ r [MOD 2*n] := calc
    d*x ≡ d*y [MOD 2*n] := (Nat.mod_modEq y _).mul_left d
    _ = d ^ ((2*n).totient)*r := by
      unfold y
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel
        (Nat.totient_pos.mpr (by omega : 0 < 2*n))]
    _ ≡ 1*r [MOD 2*n] := (Nat.ModEq.pow_totient dc).mul_right r
    _ = r := one_mul _
  have notdiv : ¬ n ∣ x := by
    intro h
    have dr := (hm.dvd_iff (Nat.dvd_mul_left n 2)).mp (dvd_mul_of_dvd_right h _)
    obtain ⟨k,ek⟩ := dr
    have hk : k < 2 := Nat.lt_of_mul_lt_mul_left (a := n) (by rw [← ek,mul_comm]; omega)
    interval_cases k <;> simp_all
  have xp : 0 < x := Nat.pos_of_ne_zero (fun e => notdiv (by rw [e]; exact dvd_zero _))
  have xn : x ≠ n := fun e => notdiv (e.symm ▸ dvd_refl n)
  by_cases small : x < n
  · refine ⟨d,1,x,by unfold d; omega,by unfold d; omega,by decide,by omega,xp,small,?_⟩
    rw [mul_one]; exact Eq.trans hm (Nat.mod_eq_of_lt lt)
  · refine ⟨a,a,2*n-x,by unfold a; omega,by unfold a; omega,
      by unfold a; omega,by unfold a; omega,by omega,by omega,?_⟩
    have good : a*a*(2*n-x) ≡ d*x [MOD 2*n] := by
      apply Nat.ModEq.add_right_cancel' (d*(2*n-x))
      rw [← add_mul, ← mul_add, Nat.add_sub_of_le xl.le]
      exact (opp.mul_right _).trans (by rw [zero_mul]; exact (Nat.dvd_mul_left ..).zero_modEq_nat)
    exact Eq.trans (good.trans hm) (Nat.mod_eq_of_lt lt)

theorem shortPrimeStep : ShortPrimeStep := by
  constructor
  · intro ℓ hl lt
    obtain ⟨p,hp,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul (ℓ/2) (by omega)
    have := hl.eq_two_or_odd
    have := hp.eq_two_or_odd
    have pl : p < ℓ := by omega
    obtain ⟨a,b,c,h⟩ := threeFactorCover p ℓ (by omega) (Nat.odd_iff.mpr (by omega))
      hl.pos (by omega) pl.ne'
    exact ⟨p,a,b,c,hp,pl,h⟩
  · rintro ⟨p,a,b,hp,lp,la,lb,e⟩
    have := Nat.mod_lt (a*b) (show 0 < 2*p by have := hp.pos; omega)
    have := hp.eq_two_or_odd
    have h : p = 5 := by omega
    subst p
    interval_cases a <;> interval_cases b <;> norm_num at e

end PrimeSupport
