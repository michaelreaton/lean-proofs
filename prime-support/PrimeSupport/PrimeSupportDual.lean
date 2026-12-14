import PrimeSupport.PrimeSupportDualStatements
import PrimeSupport.PrimeSupportModulus
import PrimeSupport.PrimeSupportMissing
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace PrimeSupport

variable {n p q m r : ℕ}

def Generates (p m : ℕ) : Prop :=
  ∀ u : ℕ, u < m → u.Coprime m → ∃ i : ℕ, p^i % m = u

theorem missing_zero : missingCount n = 0 ↔
    ∀ r < n, ¬ r.Coprime n → InRow n r := by
  classical
  simp [missingCount, Finset.filter_eq_empty_iff]

theorem partial_zero : partialMissing n = 0 ↔
    ∀ r < n, ¬ r.Coprime n → (∃ a : ℕ, a.Prime ∧ a ∣ n ∧ ¬ a ∣ r) → InRow n r := by
  classical
  rw [partialMissing, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h r hr hc he => by_contra fun ne => h (Finset.mem_range.mpr hr) ⟨hc,ne,he⟩,
    fun _h _ hr ⟨hc,ne,he⟩ => ne (_h _ (Finset.mem_range.mp hr) hc he)⟩

theorem leak_zero (hn : 0 < n) :
    leakCount n = 0 ↔ StableAt (primesOf n) n := by
  classical
  rw [leakCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x sx ne
    refine ⟨Nat.pos_of_ne_zero ne, fun a ha hax => ⟨ha, ?_⟩⟩
    exact by_contra fun nd => h (Finset.mem_range.mpr (Nat.mod_lt x hn))
      ⟨⟨x,sx,rfl⟩,ne,a,ha,hax,nd⟩
  · rintro H _ _ ⟨⟨x,sx,rfl⟩,ne,a,ha,hax,nd⟩
    exact nd ((H x sx ne).2 a ha hax).2

theorem missing_implies_partial (h : missingCount n = 0) : partialMissing n = 0 :=
  partial_zero.mpr fun r hr hc _ => missing_zero.mp h r hr hc

theorem unit_pos (hm : 1 < m) (hc : r.Coprime m) : 0 < r := by
  by_contra! h
  have : m = 1 := hc.symm.eq_one_of_dvd (by rw [show r = 0 by omega]; exact dvd_zero _)
  omega

/-- The prime stratum is a single orbit, including for composite m. -/
theorem prime_fibre (hp : p.Prime) (co : p.Coprime m) (hc : r.Coprime m) :
    InRow (p*m) (p*r) ↔ ∃ i : ℕ, p^i % m = r := by
  rw [fibreReduction _ _ _ hp.pos hc]
  constructor
  · rintro ⟨y,sy,hy⟩
    obtain ⟨i, rfl⟩ := only_power (p := p) sy
      (fun _ h _ => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2.1)
    exact ⟨i,hy⟩
  · rintro ⟨i,hi⟩
    exact ⟨_, (prime_supported (S := {a | Nat.Prime a ∧ a ∣ p ∧ ¬ a ∣ m}) hp ⟨hp,dvd_refl _,hp.coprime_iff_not_dvd.mp co⟩).pow i, hi⟩

theorem generates_of_partial (hp : p.Prime) (hm : 1 < m) (co : p.Coprime m)
    (h : partialMissing (p*m) = 0) : Generates p m := by
  intro u hu hc
  apply (prime_fibre hp co hc).mp
  apply partial_zero.mp h _ (Nat.mul_lt_mul_of_pos_left hu hp.pos)
  · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_mul_right ..,Nat.dvd_mul_right ..⟩
  · obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd hm.ne'
    refine ⟨a,ha,dvd_mul_of_dvd_right ad _,fun h' => ?_⟩
    rcases ha.dvd_mul.mp h' with ap | au
    · exact ha.ne_one ((co.of_dvd_left ap).eq_one_of_dvd ad)
    · exact ha.ne_one ((hc.of_dvd_left au).eq_one_of_dvd ad)

theorem Generates.cyclic (hm : 0 < m) (co : p.Coprime m) (h : Generates p m) :
    IsCyclic (ZMod m)ˣ := by
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨ZMod.unitOfCoprime p co, fun u => ?_⟩
  obtain ⟨i,hi⟩ := h _ (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u)
  refine ⟨(i : ℤ), ?_⟩
  dsimp only
  rw [zpow_natCast]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
    ← ZMod.natCast_mod, hi, ZMod.natCast_zmod_val]

/-- Counting the first point 1 and then the multiples of p gives the
cardinality convention of A381525 without an order-of-element convention. -/
theorem orbit_iff (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    powerCount (p*q) p = q ↔ Generates p q := by
  classical
  let A := (Finset.range (p*q)).filter fun r => ∃ i : ℕ, p^i % (p*q) = r
  let B := (Finset.Ico 1 q).image (fun u => p*u)
  have co := (Nat.coprime_primes hp hq).mpr ne
  have gt : 1 < p*q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have one : 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr gt,0,
    by rw [pow_zero,Nat.mod_eq_of_lt gt]⟩
  have nb : 1 ∉ B := by
    intro h
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
    exact hp.not_dvd_one (hu ▸ Nat.dvd_mul_right p u)
  have card : (insert 1 B).card = q := by
    rw [Finset.card_insert_of_notMem nb]
    unfold B
    rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),
      Nat.card_Ico, Nat.sub_add_cancel hq.pos]
  have mem : ∀ u, 0 < u → u < q → (p*u ∈ A ↔ ∃ i : ℕ, p^i % q = u) := by
    intro u _hu lt
    constructor
    · intro h
      obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp h
      cases i with
      | zero =>
        rw [pow_zero, Nat.mod_eq_of_lt gt] at hi
        exact (hp.not_dvd_one (hi.symm ▸ Nat.dvd_mul_right p u)).elim
      | succ i =>
        rw [pow_succ', Nat.mul_mod_mul_left] at hi
        exact ⟨i,Nat.eq_of_mul_eq_mul_left hp.pos hi⟩
    · rintro ⟨i,hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left lt hp.pos),
        i+1,by rw [pow_succ',Nat.mul_mod_mul_left,hi]⟩
  have ss : A ⊆ insert 1 B := by
    intro a ha
    obtain ⟨_,i,rfl⟩ := Finset.mem_filter.mp ha
    cases i with
    | zero => simp [Nat.mod_eq_of_lt gt]
    | succ i =>
      rw [pow_succ',Nat.mul_mod_mul_left]
      have nh : p^i % q ≠ 0 := fun e => hq.ne_one
        (((co.pow_left i).of_dvd_left (Nat.dvd_of_mod_eq_zero e)).eq_one_of_dvd (dvd_refl _))
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_,Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero nh,Nat.mod_lt _ hq.pos⟩,rfl⟩)
  change A.card = q ↔ _
  constructor
  · intro eq u lt hc
    have ha := Finset.eq_of_subset_of_card_le ss (by omega)
    have hu := unit_pos hq.one_lt hc
    apply (mem u hu lt).mp
    rw [ha]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,Finset.mem_Ico.mpr ⟨hu,lt⟩,rfl⟩)
  · intro h
    suffices insert 1 B ⊆ A by rw [Finset.Subset.antisymm ss this,card]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hB
    · exact one
    obtain ⟨u,hU,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hu,lt⟩ := Finset.mem_Ico.mp hU
    exact (mem u hu lt).mpr (h u lt
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu lt)).symm)


theorem row_zero (hn : 0 < n) : InRow n 0 :=
  ⟨n, ⟨hn,fun _ hp h => ⟨hp,h⟩⟩,Nat.mod_self _⟩

theorem orbit_row (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (gen : Generates p q)
    (lt : r < p*q) (pr : p ∣ r) : InRow (p*q) r := by
  obtain ⟨u,rfl⟩ := pr
  by_cases h : u = 0
  · rw [h,mul_zero]
    exact row_zero (Nat.mul_pos hp.pos hq.pos)
  have ul := Nat.lt_of_mul_lt_mul_left lt
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) ul)).symm
  exact (prime_fibre hp ((Nat.coprime_primes hp hq).mpr ne) hc).mpr (gen u ul hc)

theorem full_pair (h : A381525 n) : missingCount n = 0 := by
  obtain ⟨p,q,hp,hq,pq,rfl,P,Q⟩ := h
  apply missing_zero.mpr
  intro r hr hc
  obtain ⟨a,ha,ar,an⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  rcases ha.dvd_mul.mp an with ap | aq
  · have eq := (Nat.prime_dvd_prime_iff_eq ha hp).mp ap
    exact orbit_row hp hq pq.ne ((orbit_iff hp hq pq.ne).mp P) hr (eq ▸ ar)
  · rw [mul_comm p q] at Q hr ⊢
    have eq := (Nat.prime_dvd_prime_iff_eq ha hq).mp aq
    exact orbit_row hq hp pq.ne' ((orbit_iff hq hp pq.ne').mp Q) hr (eq ▸ ar)

/-- The smallest prime leaves an odd cofactor. A prime fibre filling all
of its units makes that cofactor a prime power, hence a prime here. -/
theorem squarefree_full (hn : 0 < n) (hne : n ≠ 1) (np : ¬ n.Prime)
    (hsq : Squarefree n) (H : partialMissing n = 0) : A381525 n := by
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  obtain ⟨q,eq⟩ : p ∣ n := Nat.minFac_dvd n
  have hm : ∀ a, 2 ≤ a → a ∣ p*q → p ≤ a := fun a h d =>
    Nat.minFac_le_of_dvd h (by rwa [eq])
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left (eq ▸ hn : 0 < p*q)
  have hq1 : 1 < q := by
    by_contra! h
    rw [show q = 1 by omega,mul_one] at eq
    exact np (eq.symm ▸ hp)
  rw [eq] at hsq H ⊢
  obtain ⟨co,_,sq⟩ := Nat.squarefree_mul_iff.mp hsq
  have odd : Odd q := by
    apply Nat.coprime_two_left.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have le := hm 2 (by decide) (dvd_mul_of_dvd_right h p)
    have := hp.two_le
    exact (hp.coprime_iff_not_dvd.mp co) (by rwa [show p = 2 by omega])
  have gen := generates_of_partial hp hq1 co H
  obtain ⟨a,i,ha,_,he⟩ := (ZMod.isCyclic_units_iff_of_odd odd).mp (gen.cyclic hq0 co)
  have qprime : q.Prime := by
    refine Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sq,(isPrimePow_nat_iff _).mpr
      ⟨a,i,ha,?_,he.symm⟩⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at he
    omega
  have ne := (Nat.coprime_primes hp qprime).mp co
  have lt := lt_of_le_of_ne (hm q qprime.two_le (Nat.dvd_mul_left ..)) ne
  refine ⟨p,q,hp,qprime,lt,rfl,(orbit_iff hp qprime ne).mpr gen,?_⟩
  rw [mul_comm p q] at H ⊢
  exact (orbit_iff qprime hp ne.symm).mpr (generates_of_partial qprime hp.one_lt co.symm H)

theorem partial_prime_pow (h : IsPrimePow n) : partialMissing n = 0 := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp h
  apply partial_zero.mpr
  rintro r _ hc ⟨a,ha,ad,na⟩
  obtain ⟨b,hb,br,bd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have ea := (Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow ad)
  have eb := (Nat.prime_dvd_prime_iff_eq hb hp).mp (hb.dvd_of_dvd_pow bd)
  exact (na (by rwa [ea,← eb])).elim

theorem partial_repeated (hn : 0 < n) (hsq : ¬ Squarefree n) (np : ¬ IsPrimePow n) :
    partialMissing n ≠ 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p,hp,hd⟩ := hsq
  have pd : p ∣ n := dvd_trans (Nat.dvd_mul_right ..) hd
  have other : ∃ a, Nat.Prime a ∧ a ∣ n ∧ ¬ a ∣ p := by
    by_contra! h
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) hn.ne'
      (fun {a} ha ad => (Nat.prime_dvd_prime_iff_eq ha hp).mp (h a ha ad))
    apply np
    refine (isPrimePow_nat_iff _).mpr ⟨p,_,hp,?_,eq.symm⟩
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at eq
    exact hp.not_dvd_one (eq ▸ pd)
  obtain ⟨a,ha,ad,na⟩ := other
  intro he
  apply (repeatedPrime hp hd hn np).2
  apply partial_zero.mp he (n-p) (Nat.sub_lt hn hp.pos)
  · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_sub pd (dvd_refl p),pd⟩
  · refine ⟨a,ha,ad,fun h => na ((Nat.dvd_add_iff_right h).mpr ?_)⟩
    rwa [Nat.sub_add_cancel (Nat.le_of_dvd hn pd)]

theorem full_one : missingCount 1 = 0 :=
  missing_zero.mpr fun _ _ hc => (hc (by simp)).elim

theorem full_prime (hp : p.Prime) : missingCount p = 0 := by
  apply missing_zero.mpr
  intro r hr hc
  have d := of_not_not (fun h => hc (hp.coprime_iff_not_dvd.mpr h).symm)
  rw [show r = 0 from (Nat.mod_eq_of_lt hr).symm.trans (Nat.mod_eq_zero_of_dvd d)]
  exact row_zero hp.pos

theorem full_four : missingCount 4 = 0 := by
  apply missing_zero.mpr
  intro r hr hc
  interval_cases r
  · exact row_zero (by decide)
  · exact (hc (by decide)).elim
  · exact ⟨2,⟨by decide,fun _ hp h => ⟨hp,dvd_trans h (by decide)⟩⟩,rfl⟩
  · exact (hc (by decide)).elim

theorem zeroClassification : ZeroClassification := by
  intro n hn
  have part : partialMissing n = 0 ↔ n = 1 ∨ IsPrimePow n ∨ A381525 n := by
    constructor
    · intro h
      by_cases he : n = 1
      · exact .inl he
      by_cases pp : IsPrimePow n
      · exact .inr (.inl pp)
      have sq := of_not_not (fun ns => partial_repeated hn ns pp h)
      have np : ¬ n.Prime := fun hp => pp (Nat.squarefree_and_prime_pow_iff_prime.mpr hp).2
      exact .inr (.inr (squarefree_full hn he np sq h))
    · rintro (rfl|pp|pair)
      · exact missing_implies_partial full_one
      · exact partial_prime_pow pp
      · exact missing_implies_partial (full_pair pair)
  refine ⟨⟨?_,?_⟩,part⟩
  · intro h
    rcases part.mp (missing_implies_partial h) with e | pp | pair
    · exact .inl e
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
      by_cases e : k = 1
      · exact .inr (.inl (by rwa [e,pow_one]))
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ'] at h ⊢
      have gt : p ≤ p^i := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (by omega))
      have he : p^i ≤ 2 := by
        by_contra! h2
        have keep : ∀ a : ℕ, a.Prime → a ∣ p → a ∣ p^i :=
          fun a _ ad => dvd_trans ad (dvd_pow_self _ (by omega))
        have gap := (missingBound _ _ hp.one_lt h2 keep).1
        have ht := Nat.totient_pos.mpr (show 0 < p^i by omega)
        have ne : (p^i).totient ≠ 1 := fun eq => by
          have := Nat.totient_eq_one_iff.mp eq
          omega
        omega
      have := hp.two_le
      exact .inr (.inr (.inl (by rw [show p^i = 2 by omega]; omega)))
    · exact .inr (.inr (.inr pair))
  · rintro (rfl|hp|rfl|pair)
    · exact full_one
    · exact full_prime hp
    · exact full_four
    · exact full_pair pair


theorem pair_joint (h : A381525 n) (hl : leakCount n = 0) : n = 6 := by
  obtain ⟨p,q,hp,hq,pq,rfl,P,Q⟩ := h
  have hm := missing_zero.mp (full_pair (n := p*q) (by
    exact ⟨p,q,hp,hq,pq,rfl,P,Q⟩))
  have st := (leak_zero (Nat.mul_pos hp.pos hq.pos)).mp hl
  rw [primesOf_pair hp hq] at st
  have force : ∀ u, 1 < u → u < q → p ∣ u := by
    intro u hu lt
    have hc := Nat.Prime.not_coprime_iff_dvd.mpr
      (show ∃ a, Nat.Prime a ∧ a ∣ p*u ∧ a ∣ p*q from
        ⟨p,hp,Nat.dvd_mul_right ..,Nat.dvd_mul_right ..⟩)
    obtain ⟨x,sx,eq⟩ := hm _ (Nat.mul_lt_mul_of_pos_left lt hp.pos) hc
    have pos := Nat.mul_pos hp.pos (show 0 < u by omega)
    change Supported (primesOf (p*q)) x at sx
    rw [primesOf_pair hp hq] at sx
    have ss := st x sx (by omega)
    rw [eq] at ss
    obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd hu.ne'
    have e : a = p ∨ a = q := ss.2 a ha (dvd_mul_of_dvd_right ad _)
    have := Nat.le_of_dvd (by omega : 0 < u) ad
    rwa [← show a = p by omega]
  have := hp.two_le
  by_cases e : q ≤ 3
  · rw [show p = 2 by omega, show q = 3 by omega]
  · have h2 := force 2 (by decide) (by omega)
    have h3 := force 3 (by decide) (by omega)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    omega

private theorem pair_small {q : ℕ} (hq : q.Prime) (lt : 2 < q)
    (g : Generates 2 q) : A381525 (2*q) := by
  refine ⟨2,q,Nat.prime_two,hq,lt,rfl,(orbit_iff Nat.prime_two hq lt.ne).mpr g,?_⟩
  rw [mul_comm 2 q]
  apply (orbit_iff hq Nat.prime_two lt.ne').mpr
  intro u hu co
  have := unit_pos (by decide) co
  exact ⟨0,by rw [show u = 1 by omega,pow_zero]; rfl⟩

theorem pair_six : A381525 6 := by
  apply pair_small Nat.prime_three (by decide)
  intro u hu co
  have h := unit_pos (by decide) co
  interval_cases u
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem pair_ten : A381525 10 := by
  apply pair_small (q := 5) (by decide) (by decide)
  intro u hu co
  have h := unit_pos (by decide) co
  interval_cases u
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩

theorem six_closed : leakCount 6 = 0 := by
  apply (leak_zero (by decide)).mpr
  apply (modulusClassification _ (by decide)).mpr
  exact .inr (.inr (.inr (.inr ⟨2,3,Nat.prime_two,Nat.prime_three,by decide,rfl,2,by decide,rfl⟩)))

theorem jointClassification : JointClassification := by
  intro n hn
  rw [(zeroClassification n hn).1, leak_zero hn, primesOf, modulusClassification n hn]
  constructor
  · rintro ⟨h,k⟩
    rcases h with e | hp | e | pair
    · exact .inl e
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (pair_joint pair
        ((leak_zero hn).mpr ((modulusClassification n hn).mpr k)))))
  · rintro (rfl|hp|rfl|rfl)
    · exact ⟨.inl rfl,.inl rfl⟩
    · exact ⟨.inr (.inl hp),.inr (.inl (Nat.squarefree_and_prime_pow_iff_prime.mpr hp).2)⟩
    · exact ⟨.inr (.inr (.inl rfl)),.inr (.inl
        ((isPrimePow_nat_iff _).mpr ⟨2,2,Nat.prime_two,by decide,rfl⟩))⟩
    · exact ⟨.inr (.inr (.inr pair_six)),
        (modulusClassification 6 hn).mp ((leak_zero hn).mp six_closed)⟩

theorem formulaCorrections : FormulaCorrections := by
  refine ⟨fun n h => ⟨full_pair h,pair_joint h,fun e => e.symm ▸ six_closed⟩,
    ⟨pair_ten,Nat.pos_of_ne_zero (fun h => (by decide : 10 ≠ 6) (pair_joint pair_ten h))⟩,?_⟩
  have sq : Squarefree (2*7 : ℕ) := Nat.squarefree_mul_iff.mpr ⟨by decide,
    (Nat.squarefree_and_prime_pow_iff_prime.mpr Nat.prime_two).1,
    (Nat.squarefree_and_prime_pow_iff_prime.mpr (by decide : Nat.Prime 7)).1⟩
  rw [Nat.prod_primeFactors_of_squarefree (show Squarefree 14 from sq)]
  change 0 < partialMissing 14
  apply Nat.pos_of_ne_zero
  intro h
  have gen := generates_of_partial Nat.prime_two (by decide : 1 < 7) (by decide) h
  obtain ⟨i,hi⟩ := gen 3 (by decide) (by decide)
  have rep : Repunit 2 7 := ⟨3,by decide,rfl⟩
  obtain ⟨j,hj⟩ := rep.power (by decide) (by decide) i
  rw [hi] at hj
  have h23 : 2 ∣ 3 := by
    have ne : j ≠ 0 := fun e => by rw [e,pow_zero] at hj; contradiction
    rw [hj]
    exact dvd_pow_self 2 ne
  exact (by decide : ¬ 2 ∣ 3) h23

end PrimeSupport
