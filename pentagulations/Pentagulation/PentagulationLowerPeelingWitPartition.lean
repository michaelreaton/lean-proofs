import Pentagulation.PentagulationLowerPeelingWitBand

/-!
# Partition of the faces by the pivot fan and the peeling regions
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

noncomputable abbrev peelCount (K : Disk V D F) (d₀ : D) : ℕ := (K.fanShared d₀).length + 1

noncomputable def bandLeft (hd : K.face d₀ = none) (r : ℕ) : ℕ × ℕ :=
  (K.encounters d₀ hd)[r]!

noncomputable def bandRight (hd : K.face d₀ = none) (r : ℕ) : ℕ × ℕ :=
  (K.encounters d₀ hd)[r+1]!

theorem bandLeft_zero (hd : K.face d₀ = none) : bandLeft hd 0 = (0, 0) := by
  simp [bandLeft, encounters]

theorem bandRight_last (hd : K.face d₀ = none) :
    bandRight hd (K.peelCount d₀ - 1) = (K.linkLen d₀, K.boundaryLength - 2) := by
  have he : K.peelCount d₀ - 1 + 1 = ((0, 0) :: (K.fanShared d₀).map
      (fun i => (i, K.oldIndex d₀ hd i))).length := by simp
  rw [bandRight, encounters, he]
  simp

private theorem exists_band_index {α : Type*} [Inhabited α] (f : α → ℕ) (xs : List α)
    {m j : ℕ} (hj : j < xs.length) (h₀ : f xs[0]! ≤ m) (h₁ : m < f xs[j]!) :
    ∃ r, r < j ∧ f xs[r]! ≤ m ∧ m < f xs[r+1]! := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hm : f xs[j]! ≤ m
    · exact ⟨j, by omega, hm, h₁⟩
    · obtain ⟨r, hr, hr₁, hr₂⟩ := ih (by omega) (by omega)
      exact ⟨r, by omega, hr₁, hr₂⟩

theorem exists_band_link (hd : K.face d₀ = none) {j : ℕ} (hj : j < K.linkLen d₀) :
    ∃ r : Fin (K.peelCount d₀), (bandLeft hd r).1 ≤ j ∧ j < (bandRight hd r).1 := by
  let J := K.encounters d₀ hd
  have hlen : J.length = K.peelCount d₀ + 1 := encounters_length hd
  have hlast := bandRight_last hd
  rw [bandRight, Nat.sub_add_cancel (by simp [peelCount] : 1 ≤ K.peelCount d₀)] at hlast
  obtain ⟨r, hr, h₁, h₂⟩ := exists_band_index Prod.fst J (j := K.peelCount d₀)
    (by omega) (show (bandLeft hd 0).1 ≤ j by rw [bandLeft_zero]; exact Nat.zero_le _)
    (by rw [hlast]; exact hj)
  exact ⟨⟨r, hr⟩, h₁, h₂⟩

theorem exists_band_old (hd : K.face d₀ = none) {j : ℕ} (hj : j < K.boundaryLength - 2) :
    ∃ r : Fin (K.peelCount d₀), (bandLeft hd r).2 ≤ j ∧ j < (bandRight hd r).2 := by
  let J := K.encounters d₀ hd
  have hlen : J.length = K.peelCount d₀ + 1 := encounters_length hd
  have hlast := bandRight_last hd
  rw [bandRight, Nat.sub_add_cancel (by simp [peelCount] : 1 ≤ K.peelCount d₀)] at hlast
  obtain ⟨r, hr, h₁, h₂⟩ := exists_band_index Prod.snd J (j := K.peelCount d₀)
    (by omega) (show (bandLeft hd 0).2 ≤ j by rw [bandLeft_zero]; exact Nat.zero_le _)
    (by rw [hlast]; exact hj)
  exact ⟨⟨r, hr⟩, h₁, h₂⟩

theorem band_spec (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) (r : Fin (K.peelCount d₀)) :
    K.PeelBand d₀ (bandLeft hd r) (bandRight hd r) :=
  peelBand_encounters hreg hprop hd hk (by have := r.isLt; simp [peelCount] at *; omega)

theorem bandRight_le_bandLeft (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {r s : Fin (K.peelCount d₀)} (hrs : r < s) :
    (bandRight hd r).1 ≤ (bandLeft hd s).1 ∧ (bandRight hd r).2 ≤ (bandLeft hd s).2 := by
  have h : r.val + 1 ≤ s.val := by exact hrs
  rcases lt_or_eq_of_le h with hlt | he
  · have hr : r.val + 1 < (K.encounters d₀ hd).length := by
      have := r.isLt
      simp [peelCount] at *
      omega
    have hs : s.val < (K.encounters d₀ hd).length := by
      have := s.isLt
      simp [peelCount] at *
      omega
    unfold bandRight bandLeft
    rw [getElem!_pos (K.encounters d₀ hd) (r.val + 1) hr,
      getElem!_pos (K.encounters d₀ hd) s.val hs]
    exact ⟨((encounters_pairwise_link hreg hd hk).rel_getElem_of_lt hr hs hlt).le,
      ((encounters_pairwise_old hreg hprop hd hk).rel_getElem_of_lt hr hs hlt).le⟩
  · simp [bandRight, bandLeft, he]

variable (hd : K.face d₀ = none)

abbrev BandSingle (r : Fin (K.peelCount d₀)) : Prop :=
  PeelBand.Single (bandLeft hd r) (bandRight hd r)

abbrev BandRegion (r : Fin (K.peelCount d₀)) :=
  PeelBand.Region K d₀ (bandLeft hd r) (bandRight hd r)

/-- Choose the side of every nondegenerate region. -/
noncomputable def peelRegion (hreg : K.Regular) (hprop : K.Proper) (hk : 2 ≤ K.degree (K.tail d₀))
    (r : Fin (K.peelCount d₀)) (hs : ¬ BandSingle hd r) : BandRegion hd r :=
  ((band_spec hreg hprop hd hk r).exists_region hreg hprop hd hk hs).some

variable (hreg : K.Regular) (hprop : K.Proper) (hk : 2 ≤ K.degree (K.tail d₀))

def PeelTakes (r : Fin (K.peelCount d₀)) (f : Option F) : Prop :=
  ∃ hs : ¬ BandSingle hd r, (peelRegion hd hreg hprop hk r hs).side.takes f

theorem peelTakes_avoids {r : Fin (K.peelCount d₀)} {f : Option F}
    (hf : K.PeelExceptional d₀ f) : ¬ PeelTakes hd hreg hprop hk r f :=
  fun ⟨hs, h⟩ => (peelRegion hd hreg hprop hk r hs).avoids_exceptional hf h

theorem peelTakes_across_old {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j + 1 < K.boundaryLength) :
    K.PeelExceptional d₀ (K.face (K.reverse ((K.next^[j]) d₀))) ∨
      ∃ r, PeelTakes hd hreg hprop hk r (K.face (K.reverse ((K.next^[j]) d₀))) := by
  obtain ⟨r, hl, hu⟩ := exists_band_old hd (j := j - 1) (by omega)
  have B := band_spec hreg hprop hd hk r
  by_cases hs : BandSingle hd r
  · left
    have hj : (bandLeft hd r).2 + 1 = j := by have := hs.2; omega
    rw [← hj, ← B.single_reverse_down hs, K.reverse_involutive]
    have h := B.link_le
    have h' := B.link_lt
    exact exceptional_face_down hreg hd hk (by omega)
  · exact Or.inr ⟨r, hs, (peelRegion hd hreg hprop hk r hs).takes_reverse_old B
      (by omega) (by omega)⟩

theorem peelTakes_across_link {i : ℕ} (hi : i < K.linkLen d₀) :
    K.face (K.reverse (K.down d₀ i)) = none ∨
      ∃ r, PeelTakes hd hreg hprop hk r (K.face (K.reverse (K.down d₀ i))) := by
  let j := K.linkLen d₀ - 1 - i
  have hj : j < K.linkLen d₀ := by dsimp [j]; omega
  obtain ⟨r, hl, hu⟩ := exists_band_link hd hj
  have B := band_spec hreg hprop hd hk r
  have hb := B.link_le
  dsimp [j] at hl hu
  by_cases hs : BandSingle hd r
  · left
    have he : K.linkLen d₀ - (bandRight hd r).1 = i := by have := hs.1; omega
    rw [← he, B.single_reverse_down hs, K.face_iterate]
    exact hd
  · exact Or.inr ⟨r, hs, (peelRegion hd hreg hprop hk r hs).takes_reverse_link B
      (by omega) (by omega)⟩

/-- Every nonexceptional face is selected by a peeling region. -/
theorem peelTakes_cover (f : Option F) :
    K.PeelExceptional d₀ f ∨ ∃ r, PeelTakes hd hreg hprop hk r f := by
  apply face_closure (K := K) _ (Or.inl (Or.inl rfl)) _ f
  intro d h
  by_cases ht : K.tail d = K.tail d₀
  · exact Or.inl (exceptional_of_head_pivot (by rwa [K.reverse_involutive]))
  by_cases hh : K.tail (K.reverse d) = K.tail d₀
  · exact Or.inl (exceptional_of_tail_pivot hh)
  by_cases hf : K.face d = none
  · obtain ⟨i, hi, hpow⟩ := (K.face_isCycleOn none).exists_pow_eq
      ((K.mem_faceDarts ..).mpr hd) ((K.mem_faceDarts ..).mpr hf)
    change i < K.boundaryLength at hi
    have hiter : (K.next^[i]) d₀ = d := (Equiv.Perm.coe_pow _ _).symm ▸ hpow
    have hi₁ : 1 ≤ i := by
      by_contra! h
      have he : i = 0 := by omega
      subst i
      exact ht (congrArg K.tail hiter.symm)
    have hi₂ : i + 1 < K.boundaryLength := by
      by_contra! h
      have he : i + 1 = K.boundaryLength := by omega
      apply hh
      rw [← K.facial_step, ← hiter, ← Function.iterate_succ_apply' K.next i d₀,
        show i.succ = K.boundaryLength by omega,
        K.boundary_period d₀ hd]
    rw [← hiter]
    exact peelTakes_across_old hd hreg hprop hk hi₁ hi₂
  rcases h with hfan | ⟨r, hs, htakes⟩
  · obtain ⟨i, hi, rfl⟩ := exists_down_of_pivot_face hreg hd hk hf hfan ht hh
    exact (peelTakes_across_link hd hreg hprop hk hi).imp_left Or.inl
  · let R := peelRegion hd hreg hprop hk r hs
    by_cases hseam : R.fence.OnSeam d
    · rcases hseam with ⟨t, he⟩ | ⟨t, he⟩
      · exact False.elim (R.side.not_takes_forward t (he ▸ htakes))
      · exact Or.inl (he ▸ R.fence_exceptional (band_spec hreg hprop hd hk r) hreg hd hk t)
    · exact Or.inr ⟨r, hs, (R.side.takes_reverse_iff_of_off d hseam).mpr htakes⟩

end Pentagulation.LowerBridge.Disk
