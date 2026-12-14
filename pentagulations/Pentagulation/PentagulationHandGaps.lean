import Pentagulation.PentagulationHandWordGeo
import Pentagulation.PentagulationHandMain

/-!
# The three remaining gaps

`EarLemma`, `LeafRimBound` and `ChordlessRimBound`, from the spoke word of
the disk (`Geo.word`) and the word bounds of `PentagulationHandWord`.

* Ear: with one interior vertex use `ear_of_singleton`; otherwise every
  interior vertex is a label, so the word has two mids with different labels,
  and their middle spokes sit at two low rim vertices that are not the ends
  of one rim edge.
* Leaf: only the ends of the given rim edge can be low, so no two mids carry
  different labels and some interior vertex has no rim neighbour. The leaf
  word bound then caps the number of spokes, and each other rim vertex
  carries at least two spokes.
* Chordless: all rim degrees are at least four, so the word has no mid and at
  most `24` spokes, while each rim vertex carries at least two.

The argument follows Kabenyuk, *Minimal pentagulations of n-gons*,
arXiv:2412.09161v1, §3 (Lemmas 3.4–3.10, Remark 3.9).
-/

namespace Pentagulation.Hand

open LowerBridge LowerBridge.Disk Geo
open scoped Classical

section Helpers

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {a₀ : D}

omit [DecidableEq D] [DecidableEq F] in
theorem degree_le_spokesAt (hch : Chordless K) {u : V} (hu : K.OnBoundary u) :
    K.degree u ≤ (spokesAt' K u).card + 2 := by
  calc K.degree u ≤ _ := K.degree_le_inward_add_two hch hu
    _ = (spokesAt' K u).card + 2 := by
      congr 1; congr 1; ext e; simp [spokesAt']

omit [DecidableEq D] [DecidableEq F] in
theorem exists_spoke (hch : Chordless K) {u : V} (hu : K.OnBoundary u)
    (hd : 3 ≤ K.degree u) : ∃ e, IsSpoke K e := by
  have h := degree_le_spokesAt hch hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (spokesAt' K u).card)
  simp only [spokesAt', Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨e, he.1 ▸ hu, he.2⟩

omit [DecidableEq D] in
theorem card_spokes_eq_sum (h₀ : K.face a₀ = none) :
    nS K a₀ = ∑ u ∈ K.boundaryVertices, (spokesAt' K u).card := by
  rw [nS_eq h₀, Finset.card_eq_sum_card_fiberwise (f := K.tail) (t := K.boundaryVertices)
    (fun d hd => (K.mem_boundaryVertices _).mpr (Finset.mem_filter.mp hd).2.1)]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1; ext e
  simp only [spokesAt', IsSpoke, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ (K.mem_boundaryVertices u).mp hu, h2⟩, h3⟩

theorem succ_mod_inj {n m m' : ℕ} (hn : 0 < n) (hm : m < n) (hm' : m' < n)
    (h : (m + 1) % n = (m' + 1) % n) : m = m' := by
  have c := succ_mod_cases hn m
  have c' := succ_mod_cases hn m'
  rw [Nat.mod_eq_of_lt hm] at c
  rw [Nat.mod_eq_of_lt hm'] at c'
  omega

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem rimEdge_ends' {x y : V} (h : RimEdge K x y) :
    K.OnBoundary x ∧ K.OnBoundary y ∧ x ≠ y := by
  have one {u v : V} (h : RimAdj K u v) : K.OnBoundary u ∧ K.OnBoundary v ∧ u ≠ v := by
    obtain ⟨d, hf, rfl, rfl⟩ := h
    exact ⟨⟨d, rfl, hf⟩, ⟨K.next d, K.facial_step d, (K.face_next d).trans hf⟩,
      K.endpoints_ne d⟩
  rcases h with h | h
  · exact one h
  · obtain ⟨a, b, c⟩ := one h; exact ⟨b, a, c.symm⟩

omit [DecidableEq F] in
theorem two_low_of_mids (hch : Chordless K) (h₀ : K.face a₀ = none) (hN : 0 < nS K a₀)
    {t t' : ℕ} (hm : MidAt K a₀ t) (hm' : MidAt K a₀ t') (hne : lab K a₀ t ≠ lab K a₀ t') :
    ∃ u w, Low K u ∧ Low K w ∧ u ≠ w ∧ ¬ RimEdge K u w :=
  ⟨_, _, low_of_mid h₀ hN hch hm, low_of_mid h₀ hN hch hm', mid_tail_ne h₀ hN hm hm' hne,
    not_rimEdge_mids h₀ hN hm hm' hne⟩

end Helpers

/-- **The ear step.** -/
theorem earLemma : EarLemma := by
  intro V D F _ _ _ _ _ _ K hreg _ hch _ hne hnb
  obtain ⟨a₀, h₀⟩ := K.outer_nonempty
  rcases Nat.lt_or_ge K.interiorVertices.card 2 with h1 | h2
  · exact ear_of_singleton K hreg hch (by have := Finset.card_pos.mpr hne; omega)
  · have spoke_of {v : V} (hv : ¬ K.OnBoundary v) :
        ∃ d, K.tail d = v ∧ IsSpoke K (K.reverse d) := by
      obtain ⟨d, hdv, hdb⟩ := hnb v hv
      exact ⟨d, hdv, hdb, by rw [K.reverse_involutive, hdv]; exact hv⟩
    obtain ⟨v, hv⟩ := hne
    obtain ⟨d, -, hs⟩ := spoke_of ((K.mem_interiorVertices v).mp hv)
    have hN := nS_pos h₀ hs
    have hall : ∀ v ∈ (word hreg h₀ hN).interior, ∃ t, (word hreg h₀ hN).L t = v := by
      intro v hv
      obtain ⟨d, hdv, hs⟩ := spoke_of ((K.mem_interiorVertices v).mp hv)
      obtain ⟨t, -, e⟩ := spk_surj h₀ hN hs
      refine ⟨t, ?_⟩
      change K.tail (K.reverse (spk K a₀ t)) = v
      rw [e, K.reverse_involutive, hdv]
    obtain ⟨t, t', hm, hm', hl⟩ := Word.two_mids (word hreg h₀ hN) hall h2
    exact two_low_of_mids hch h₀ hN hm hm' hl

/-- **The six-vertex leaf bound.** -/
theorem leafRimBound : LeafRimBound := by
  intro V D F _ _ _ _ _ _ K hreg hprop hch hb e₁ e₂ he hdeg h6
  obtain ⟨a₀, h₀⟩ := K.outer_nonempty
  obtain ⟨hx, hy, hne12⟩ := rimEdge_ends' he
  have hlow : ∀ u, Low K u → u = e₁ ∨ u = e₂ := by
    rintro u ⟨hu, hd⟩
    by_contra hc
    push Not at hc
    have := hdeg u hu hc.1 hc.2
    omega
  have no_two : ∀ u w, Low K u → Low K w → u ≠ w → ¬ RimEdge K u w → False := by
    intro u w hu hw hne hre
    rcases hlow u hu with rfl | rfl <;> rcases hlow w hw with rfl | rfl
    · exact hne rfl
    · exact hre he
    · exact hre (rimEdge_symm K he)
    · exact hne rfl
  obtain ⟨z, hzb, hzn⟩ : ∃ z, ¬ K.OnBoundary z ∧ ¬ HasRimNeighbour K z := by
    by_contra hc
    push Not at hc
    have hne : K.interiorVertices.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, w, hu, hw, huw, hre⟩ := earLemma V D F K hreg hprop hch hb hne hc
    exact no_two u w hu hw huw hre
  obtain ⟨u₀, hu₀, hu₁, hu₂⟩ := exists_boundary_ne K hb e₁ e₂
  obtain ⟨e, hse⟩ := exists_spoke hch hu₀ (by have := hdeg u₀ hu₀ hu₁ hu₂; omega)
  have hN := nS_pos h₀ hse
  have hzl : ∀ t, (word hreg h₀ hN).L t ≠ z := by
    intro t ht
    apply hzn
    refine ⟨K.reverse (spk K a₀ t), ht, ?_⟩
    rw [K.reverse_involutive]; exact (spk_spec hN t).1.1
  have hmid : ∀ t t', (word hreg h₀ hN).Mid t → (word hreg h₀ hN).Mid t' →
      (word hreg h₀ hN).L t = (word hreg h₀ hN).L t' := by
    intro t t' hm hm'
    by_contra hl
    obtain ⟨u, w, hu, hw, huw, hre⟩ := two_low_of_mids hch h₀ hN hm hm' hl
    exact no_two u w hu hw huw hre
  have hmemN {m : ℕ} (hm : m ∈ (Finset.range (word hreg h₀ hN).N).filter
      fun t => (word hreg h₀ hN).Mid t) :
      m < nS K a₀ ∧ MidAt K a₀ m :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hm2 : (word hreg h₀ hN).midCount ≤ 2 := by
    unfold Word.SpokeWord.midCount
    calc _ ≤ ({e₁, e₂} : Finset V).card := by
          apply Finset.card_le_card_of_injOn (fun m => K.tail (spk K a₀ (m + 1)))
          · intro m hm
            obtain ⟨-, hm⟩ := hmemN hm
            rcases hlow _ (low_of_mid h₀ hN hch hm) with h | h <;> simp [h]
          · intro m hm m' hm' h
            obtain ⟨hmN, hm⟩ := hmemN hm
            obtain ⟨hmN', -⟩ := hmemN hm'
            have := mid_alone h₀ hN hm (spk_spec hN (m' + 1)).1 h.symm
            exact (succ_mod_inj hN hmN hmN' ((spk_eq_iff hN _ _).mp this.symm))
      _ ≤ 2 := Finset.card_le_two
  have hmc : (word hreg h₀ hN).midCount ≤ (spokesAt' K e₁).card + (spokesAt' K e₂).card := by
    unfold Word.SpokeWord.midCount
    calc _ ≤ (spokesAt' K e₁ ∪ spokesAt' K e₂).card := by
          apply Finset.card_le_card_of_injOn (fun m => spk K a₀ (m + 1))
          · intro m hm
            obtain ⟨-, hm⟩ := hmemN hm
            have hs := (spk_spec hN (m + 1)).1
            rcases hlow _ (low_of_mid h₀ hN hch hm) with h | h
            · exact Finset.mem_union_left _
                (by simp only [spokesAt', Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨h, hs.2⟩)
            · exact Finset.mem_union_right _
                (by simp only [spokesAt', Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨h, hs.2⟩)
          · intro m hm m' hm' h
            exact succ_mod_inj hN (hmemN hm).1 (hmemN hm').1 ((spk_eq_iff hN _ _).mp h)
      _ ≤ _ := Finset.card_union_le _ _
  obtain ⟨hb1, hb2⟩ := Word.leaf_word_bound (word hreg h₀ hN) z
    ((K.mem_interiorVertices z).mpr hzb) hzl h6 hmid hm2
  have hb1' : nS K a₀ ≤ 10 + (word hreg h₀ hN).midCount := hb1
  have hb2' : nS K a₀ ≤ 11 := hb2
  have hxB := (K.mem_boundaryVertices e₁).mpr hx
  have hyB : e₂ ∈ K.boundaryVertices.erase e₁ :=
    Finset.mem_erase.mpr ⟨hne12.symm, (K.mem_boundaryVertices e₂).mpr hy⟩
  let M := (K.boundaryVertices.erase e₁).erase e₂
  have hM : M.card = K.boundaryLength - 2 := by
    simp [M, Finset.card_erase_of_mem hyB, Finset.card_erase_of_mem hxB, Nat.sub_sub]
  have hsum : 2 * M.card ≤ ∑ u ∈ M, (spokesAt' K u).card := by
    calc
      2 * M.card = ∑ _u ∈ M, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨huy, hux, hub⟩ := Finset.mem_erase.mp hu |>.imp_right Finset.mem_erase.mp
        have hb := (K.mem_boundaryVertices u).mp hub
        have hd := hdeg u hb hux huy
        have hs := degree_le_spokesAt hch hb
        omega
  have hs := card_spokes_eq_sum (a₀ := a₀) h₀
  rw [← Finset.add_sum_erase _ _ hxB, ← Finset.add_sum_erase _ _ hyB] at hs
  change _ = _ + (_ + ∑ u ∈ M, _) at hs
  constructor
  · omega
  · intro h₁ h₂
    have := degree_le_spokesAt hch hx
    have := degree_le_spokesAt hch hy
    omega

/-- **The whole-disk rim bound.** -/
theorem chordlessRimBound : ChordlessRimBound := by
  intro V D F _ _ _ _ _ _ K hreg _ hch hdeg h12
  obtain ⟨a₀, h₀⟩ := K.outer_nonempty
  have hu₀ : K.OnBoundary (K.tail a₀) := ⟨a₀, rfl, h₀⟩
  obtain ⟨e, hse⟩ := exists_spoke hch hu₀ (by have := hdeg _ hu₀; omega)
  have hN := nS_pos h₀ hse
  have hno : ∀ t, ¬ (word hreg h₀ hN).Mid t := by
    intro t hm
    have hl := low_of_mid h₀ hN hch hm
    have := hdeg _ hl.1
    have := hl.2
    omega
  have hb : nS K a₀ ≤ 24 := Word.chordless_word_bound (word hreg h₀ hN) hno h12
  have hs := card_spokes_eq_sum (a₀ := a₀) h₀
  have hsum : 2 * K.boundaryVertices.card ≤ ∑ u ∈ K.boundaryVertices, (spokesAt' K u).card := by
    calc
      2 * K.boundaryVertices.card = ∑ _u ∈ K.boundaryVertices, (2 : ℕ) := by
        simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hb := (K.mem_boundaryVertices u).mp hu
        have := degree_le_spokesAt hch hb
        have := hdeg u hb
        omega
  rw [K.card_boundaryVertices] at hsum
  omega

end Pentagulation.Hand
