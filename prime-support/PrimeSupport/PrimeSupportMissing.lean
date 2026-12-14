import PrimeSupport.PrimeSupportMissingStatements

namespace PrimeSupport

theorem fibreReduction : FibreReduction := by
  intro d m u hd hu
  constructor
  · rintro ⟨x, ⟨hx,sx⟩, he⟩
    have dx : d ∣ x := (Nat.dvd_mod_iff (Nat.dvd_mul_right d m)).mp
      (he.symm ▸ Nat.dvd_mul_right d u)
    obtain ⟨y, rfl⟩ := dx
    rw [Nat.mul_mod_mul_left] at he
    have ey := Nat.eq_of_mul_eq_mul_left hd he
    refine ⟨y, ⟨Nat.pos_of_mul_pos_left hx, ?_⟩,ey⟩
    intro p hp py
    have nd : ¬ p ∣ m := by
      intro pm
      have pu : p ∣ u := ey ▸ (Nat.dvd_mod_iff pm).mpr py
      exact hp.ne_one ((hu.of_dvd_left pu).eq_one_of_dvd pm)
    exact ⟨hp, (hp.dvd_mul.mp (sx p hp (dvd_mul_of_dvd_right py d)).2).resolve_right nd, nd⟩
  · rintro ⟨y, ⟨hy,sy⟩, rfl⟩
    refine ⟨d*y, ⟨Nat.mul_pos hd hy, ?_⟩, Nat.mul_mod_mul_left ..⟩
    intro p hp h
    exact ⟨hp, dvd_mul_of_dvd_left ((hp.dvd_mul.mp h).elim id (fun py => (sy p hp py).2.1)) m⟩

/-- When all support remains in m, the only reachable unit is 1. -/
theorem singleUnit {d m u : ℕ} (hd : 0 < d) (hm : 1 < m) (hu : u.Coprime m)
    (keep : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) :
    InRow (d*m) (d*u) ↔ u = 1 := by
  rw [fibreReduction d m u hd hu]
  constructor
  · rintro ⟨y, ⟨_,sy⟩, rfl⟩
    have ey : y = 1 := by
      by_contra ne
      obtain ⟨p,hp,py⟩ := Nat.exists_prime_and_dvd ne
      obtain ⟨_,pd,pm⟩ := sy p hp py
      exact pm (keep p hp pd)
    rw [ey, Nat.mod_eq_of_lt hm]
  · intro he
    exact ⟨1, ⟨by decide, fun _ hp h => (hp.not_dvd_one h).elim⟩, (Nat.mod_eq_of_lt hm).trans he.symm⟩

theorem missingBound : MissingBound := by
  classical
  intro d m hd hm keep
  have hpos : 0 < d := by omega
  have gap : ∀ u, u.Coprime m → u ≠ 1 → ¬ InRow (d*m) (d*u) :=
    fun u hu hn h => hn ((singleUnit hpos (by omega) hu keep).mp h)
  constructor
  · let units := (Finset.range m).filter fun a => m.Coprime a
    have h1 : 1 ∈ units := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    change units.card - 1 ≤ _
    rw [← Finset.card_erase_of_mem h1]
    unfold missingCount
    apply Finset.card_le_card_of_injOn (fun u => d*u)
    · intro u hu
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hu
      obtain ⟨lt,co⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp lt) hpos), ?_, gap u co.symm ne⟩
      intro hc
      exact hd.ne' ((hc.of_dvd_left (Nat.dvd_mul_right d u)).eq_one_of_dvd (Nat.dvd_mul_right d m))
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpos h
  · rw [show d*m-d = d*(m-1) by rw [Nat.mul_sub, mul_one]]
    exact gap _ ((Nat.coprime_self_sub_left (by omega)).mpr (by simp)) (by omega)

/-- For a non-prime-power n, every repeated prime p yields the explicit missing residue n-p. -/
theorem repeatedPrime {n p : ℕ} (hp : p.Prime) (h : p*p ∣ n) (hn : 0 < n)
    (hne : ¬ IsPrimePow n) :
    0 < missingCount n ∧ ¬ InRow n (n-p) := by
  obtain ⟨t, rfl⟩ := h
  rw [mul_assoc] at *
  have hpos : 0 < p*t := Nat.pos_of_mul_pos_left hn
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd hpos (Nat.dvd_mul_right p t)
  have hm : 2 < p*t := by
    by_contra! he
    apply hne
    exact (isPrimePow_nat_iff _).mpr ⟨p,2,hp,by decide,by rw [pow_two, show p*t = p by omega]⟩
  have keep : ∀ a : ℕ, a.Prime → a ∣ p → a ∣ p*t :=
    fun _ _ ad => dvd_mul_of_dvd_left ad t
  obtain ⟨hb,hw⟩ := missingBound _ _ hp.one_lt hm keep
  have ht := Nat.totient_pos.mpr hpos
  have ht' : (p*t).totient ≠ 1 := fun e => by
    have := Nat.totient_eq_one_iff.mp e
    omega
  exact ⟨by omega, hw⟩

theorem a381803 : A381803Conjecture := by
  intro n hn hsq hne
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨_,hp,h⟩ := hsq
  exact (repeatedPrime hp h hn hne).1

end PrimeSupport
