import Pentagulation.PentagulationLowerPeelingPlanarSpaces

/-!
# Each face class of a subgraph is bounded by at least three of its edges

Let `H` be a reverse-closed set of darts of a combinatorial disk and let `cls` label the
faces (outer face included) so that the two sides of every dart outside `H` get the same
label. If at least two labels occur, every label `c` that occurs is carried by at least
three darts of `H`.

Proof: the coboundary `y` of the indicator of `c` is nonzero (the indicator is not
constant), lives on `H`, and has an even number of nonzero darts leaving each vertex. A
nonempty such set of darts has at least three vertices as tails (no loops and no parallel
edges), each the tail of at least two of its darts, so it has at least six darts; exactly
half of them have their face labelled `c`.
-/

namespace Pentagulation.LowerBridge.PlanarBound

open Module Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

/-- A nonempty reverse-closed dart set with even out-degree at every vertex has at least six
darts. -/
theorem six_le_card [DecidableEq V] (Y : Finset D) (hY : ∀ d ∈ Y, K.reverse d ∈ Y)
    (heven : ∀ v, Even (Y.filter fun d => K.tail d = v).card) (hne : Y.Nonempty) :
    6 ≤ Y.card := by
  have two_le : ∀ d ∈ Y, 2 ≤ (Y.filter fun e => K.tail e = K.tail d).card := by
    intro d hd
    have hpos : 0 < (Y.filter fun e => K.tail e = K.tail d).card :=
      card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, rfl⟩⟩
    obtain ⟨m, hm⟩ := heven (K.tail d)
    omega
  obtain ⟨d₀, hd₀⟩ := hne
  obtain ⟨d₁, hd₁, hne⟩ := Finset.exists_mem_ne (two_le d₀ hd₀) d₀
  rw [mem_filter] at hd₁
  have h01 : K.tail d₀ ≠ K.tail (K.reverse d₀) := K.endpoints_ne d₀
  have h02 : K.tail d₀ ≠ K.tail (K.reverse d₁) := hd₁.2 ▸ K.endpoints_ne d₁
  have h12 : K.tail (K.reverse d₀) ≠ K.tail (K.reverse d₁) :=
    fun h => hne (K.unique_dart (Prod.ext hd₁.2 h.symm))
  have hcard := Finset.card_eq_sum_card_fiberwise (f := K.tail) (s := Y) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  have hle := Finset.sum_le_sum_of_subset (f := fun w => (Y.filter fun e => K.tail e = w).card)
    (subset_univ ({K.tail d₀, K.tail (K.reverse d₀), K.tail (K.reverse d₁)} : Finset V))
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton] at hle
  have := two_le d₀ hd₀
  have := two_le (K.reverse d₀) (hY d₀ hd₀)
  have := two_le (K.reverse d₁) (hY d₁ hd₁.1)
  omega

/-- Every label carried by some face, when another label is too, is carried by at least
three darts of `H`. -/
theorem three_le_card_label [DecidableEq V] [DecidableEq D] {α : Type} [DecidableEq α]
    (H : Finset D) (cls : Option F → α)
    (hcls : ∀ d, d ∉ H → cls (K.face d) = cls (K.face (K.reverse d)))
    (c : α) (hc : ∃ f, cls f = c) (hc' : ∃ f, cls f ≠ c) :
    3 ≤ (H.filter fun d => cls (K.face d) = c).card := by
  let x : Option F → ZMod 2 := fun f => if cls f = c then 1 else 0
  let y := cob K x
  let Y := univ.filter fun d => y d ≠ 0
  have hy (d : D) : y d ≠ 0 ↔ ¬ (cls (K.face d) = c ↔ cls (K.face (K.reverse d)) = c) :=
    zmod_ite_add_ite_ne_zero _ _
  have hYH : Y ⊆ H := by
    intro d hd
    by_contra hdH
    have := (hy d).mp (mem_filter.mp hd).2
    rw [hcls d hdH] at this
    exact this Iff.rfl
  have hYr : ∀ d ∈ Y, K.reverse d ∈ Y := by
    intro d hd
    have h := (hy d).mp (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_univ _, (hy _).mpr ?_⟩
    rw [K.reverse_involutive d]
    exact fun h' => h h'.symm
  have heven (v : V) : Even (Y.filter fun d => K.tail d = v).card := by
    have h := congrFun (bd_cob K x) v
    rw [bd_apply, zmod_sum_eq_card, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even] at h
    convert h using 2
    ext d
    simp only [Y, mem_filter, mem_univ, true_and]
    exact and_comm
  have hne : Y.Nonempty := by
    by_contra hY
    rw [Finset.not_nonempty_iff_eq_empty] at hY
    have hzero : cob K x = 0 := by
      funext d
      by_contra hd
      have : d ∈ Y := mem_filter.mpr ⟨mem_univ _, hd⟩
      rw [hY] at this
      exact absurd this (Finset.notMem_empty d)
    obtain ⟨f, hf⟩ := hc
    obtain ⟨g, hg⟩ := hc'
    have := eq_of_cob_eq_zero K hzero f g
    simp [x, hf, hg] at this
  have h6 := six_le_card K Y hYr heven hne
  -- exactly half of `Y` has its face labelled `c`
  let Yc := Y.filter fun d => cls (K.face d) = c
  have hhalf : (Y.filter fun d => ¬ cls (K.face d) = c).card = Yc.card := by
    refine Finset.card_nbij' K.reverse K.reverse ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Yc, mem_coe, mem_filter] at hd ⊢
      have h := (hy d).mp (mem_filter.mp hd.1).2
      exact ⟨hYr d hd.1, by tauto⟩
    · intro d hd
      simp only [Yc, mem_coe, mem_filter] at hd ⊢
      have h := (hy d).mp (mem_filter.mp hd.1).2
      exact ⟨hYr d hd.1, by tauto⟩
    · intro d _; exact K.reverse_involutive d
    · intro d _; exact K.reverse_involutive d
  have hsplit : Yc.card + (Y.filter fun d => ¬ cls (K.face d) = c).card = Y.card :=
    Finset.card_filter_add_card_filter_not _
  have hsub : Yc ⊆ H.filter fun d => cls (K.face d) = c := by
    intro d hd
    simp only [Yc, mem_filter] at hd ⊢
    exact ⟨hYH hd.1, hd.2⟩
  have := Finset.card_le_card hsub
  omega

/-- Summed over labels: with at least two labels occurring and every label occurring, `H`
has at least three darts per label. -/
theorem three_mul_card_le [DecidableEq V] [DecidableEq D] {α : Type} [Fintype α]
    [DecidableEq α] (H : Finset D) (cls : Option F → α) (hsurj : Function.Surjective cls)
    (hcls : ∀ d, d ∉ H → cls (K.face d) = cls (K.face (K.reverse d)))
    (htwo : 2 ≤ Fintype.card α) : 3 * Fintype.card α ≤ H.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d => cls (K.face d)) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _)), mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.card_nsmul_le_sum _ _ _ fun c _ => three_le_card_label K H cls hcls c
    (hsurj c) ?_
  obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card htwo c
  obtain ⟨f, hf⟩ := hsurj c'
  exact ⟨f, hf ▸ hc'⟩

end Pentagulation.LowerBridge.PlanarBound
