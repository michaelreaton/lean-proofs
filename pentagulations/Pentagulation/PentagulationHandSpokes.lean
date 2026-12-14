import Pentagulation.PentagulationHandLeaf
import Pentagulation.PentagulationLowerChordlessCorners

/-!
# Degree counts for the untriangulated interior graph

Count each spoke from its rim endpoint. The five darts at an interior
vertex split into interior darts and reversed spokes. Together with the
rim degree lower bounds this gives the counting steps for the six-vertex
leaf and the whole chordless disk. For the disk argument, see Kabenyuk,
*Minimal pentagulations of n-gons*, arXiv:2412.09161v1, §3.

Of this file the final proof uses only `ear_of_singleton`. The counting
lemmas `interior_darts_add_spokes`,
`leaf_rim_bound_of_twenty_interior_darts`,
`chordless_rim_bound_of_min_interior_degree` and `ear_between` belong to an
earlier route that the spoke word replaced.
-/

namespace Pentagulation.Hand

open LowerBridge
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

/-- Darts from the rim into the interior, one for each spoke. -/
noncomputable def spokes : Finset D :=
  Finset.univ.filter fun d => K.OnBoundary (K.tail d) ∧ ¬ K.OnBoundary (K.tail (K.reverse d))

/-- Darts whose two endpoints are interior. -/
noncomputable def interiorDarts : Finset D :=
  Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d) ∧ ¬ K.OnBoundary (K.tail (K.reverse d))

private noncomputable def spokesAt (u : V) : Finset D :=
  (spokes K).filter fun d => K.tail d = u

omit [DecidableEq D] [DecidableEq F] in
private theorem spokesAt_eq (u : V) (hu : K.OnBoundary u) :
    spokesAt K u = Finset.univ.filter fun d => K.tail d = u ∧
      ¬ K.OnBoundary (K.tail (K.reverse d)) := by
  ext d
  simp only [spokesAt, spokes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.symm ▸ hu, h.2⟩, h.1⟩⟩

omit [DecidableEq D] in
private theorem card_spokes_eq_sum :
    (spokes K).card = ∑ u ∈ K.boundaryVertices, (spokesAt K u).card := by
  exact Finset.card_eq_sum_card_fiberwise (s := spokes K) (t := K.boundaryVertices)
    (f := K.tail) (fun d hd => (K.mem_boundaryVertices _).mpr (Finset.mem_filter.mp hd).2.1)

omit [DecidableEq D] in
/-- Partition of the degree sum at the interior vertices. -/
theorem interior_darts_add_spokes (hreg : K.Regular) :
    (interiorDarts K).card + (spokes K).card = 5 * K.interiorVertices.card := by
  have hout := K.card_tail_interior hreg
  have hio := K.card_in_out_eq
  change _ = (spokes K).card at hio
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d => ¬ K.OnBoundary (K.tail d))
    (p := fun d => ¬ K.OnBoundary (K.tail (K.reverse d)))
  simp only [Finset.filter_filter, not_not] at hsplit
  change (interiorDarts K).card + _ = _ at hsplit
  rw [hio, hout] at hsplit
  exact hsplit

omit [DecidableEq F] in
private theorem rim_spoke_lower (hch : Chordless K) {u : V} (hu : K.OnBoundary u) :
    K.degree u ≤ (spokesAt K u).card + 2 := by
  rw [spokesAt_eq K u hu]
  exact K.degree_le_inward_add_two hch hu

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
private theorem rimEdge_ends {x y : V} (h : RimEdge K x y) :
    K.OnBoundary x ∧ K.OnBoundary y ∧ x ≠ y := by
  have one {u v : V} (h : RimAdj K u v) :
      K.OnBoundary u ∧ K.OnBoundary v ∧ u ≠ v := by
    obtain ⟨d, hf, rfl, rfl⟩ := h
    exact ⟨⟨d, rfl, hf⟩, ⟨K.next d, K.facial_step d, (K.face_next d).trans hf⟩,
      K.endpoints_ne d⟩
  rcases h with h | h
  · exact one h
  · obtain ⟨hy, hx, hne⟩ := one h
    exact ⟨hx, hy, hne.symm⟩

/-- Ten interior edges suffice for both leaf rim estimates at order six. -/
theorem leaf_rim_bound_of_twenty_interior_darts (hreg : K.Regular) (hch : Chordless K)
    {x y : V} (hxy : RimEdge K x y)
    (hdeg : ∀ u, K.OnBoundary u → u ≠ x → u ≠ y → 4 ≤ K.degree u)
    (h6 : K.interiorVertices.card = 6) (hinner : 20 ≤ (interiorDarts K).card) :
    K.boundaryLength ≤ 7 ∧ (K.degree x = 3 → K.degree y = 3 → K.boundaryLength ≤ 6) := by
  obtain ⟨hx, hy, hne⟩ := rimEdge_ends K hxy
  have hxB := (K.mem_boundaryVertices x).mpr hx
  have hyB : y ∈ K.boundaryVertices.erase x :=
    Finset.mem_erase.mpr ⟨hne.symm, (K.mem_boundaryVertices y).mpr hy⟩
  let M := (K.boundaryVertices.erase x).erase y
  have hM : M.card = K.boundaryLength - 2 := by
    simp [M, Finset.card_erase_of_mem hyB, Finset.card_erase_of_mem hxB, Nat.sub_sub]
  have hsum : 2 * M.card ≤ ∑ u ∈ M, (spokesAt K u).card := by
    calc
      2 * M.card = ∑ _u ∈ M, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨huy, hux, hub⟩ := Finset.mem_erase.mp hu |>.imp_right Finset.mem_erase.mp
        have hb := (K.mem_boundaryVertices u).mp hub
        have hd := hdeg u hb hux huy
        have hs := rim_spoke_lower K hch hb
        omega
  have hs := card_spokes_eq_sum K
  rw [← Finset.add_sum_erase _ _ hxB, ← Finset.add_sum_erase _ _ hyB] at hs
  change _ = _ + (_ + ∑ u ∈ M, _) at hs
  have hpart := interior_darts_add_spokes K hreg
  have hb := K.boundaryLength_ge_two
  constructor
  · omega
  · intro h₁ h₂
    have := rim_spoke_lower K hch hx
    have := rim_spoke_lower K hch hy
    omega

/-- The whole-disk rim estimate follows from the minimum interior degree
three condition in the induced interior graph. -/
theorem chordless_rim_bound_of_min_interior_degree (hreg : K.Regular) (hch : Chordless K)
    (hdeg : ∀ u, K.OnBoundary u → 4 ≤ K.degree u)
    (hn : K.interiorVertices.card ≤ 12)
    (hinner : ∀ u, ¬ K.OnBoundary u → 3 ≤ ((interiorDarts K).filter fun d => K.tail d = u).card) :
    K.boundaryLength ≤ 12 := by
  have hcard := Finset.card_eq_sum_card_fiberwise (s := interiorDarts K) (t := K.interiorVertices)
    (f := K.tail) (fun d hd => (K.mem_interiorVertices _).mpr (Finset.mem_filter.mp hd).2.1)
  have hin : 3 * K.interiorVertices.card ≤ (interiorDarts K).card := by
    rw [hcard]
    calc
      3 * K.interiorVertices.card = ∑ _u ∈ K.interiorVertices, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu => hinner u ((K.mem_interiorVertices u).mp hu)
  have hsp : 2 * K.boundaryLength ≤ (spokes K).card := by
    rw [card_spokes_eq_sum K, ← K.card_boundaryVertices]
    calc
      2 * K.boundaryVertices.card = ∑ _u ∈ K.boundaryVertices, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hb := (K.mem_boundaryVertices u).mp hu
        have := rim_spoke_lower K hch hb
        have := hdeg u hb
        omega
  have := interior_darts_add_spokes K hreg
  omega

/-- With a single interior vertex, all rim vertices are low, and the
five interior darts give enough rim vertices to choose nonadjacent ones. -/
theorem ear_of_singleton (hreg : K.Regular) (hch : Chordless K)
    (h1 : K.interiorVertices.card = 1) :
    ∃ u w, Low K u ∧ Low K w ∧ u ≠ w ∧ ¬ RimEdge K u w := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hvint : ¬ K.OnBoundary v := (K.mem_interiorVertices v).mp (hv.symm ▸ Finset.mem_singleton_self v)
  have only_v {w : V} (hw : ¬ K.OnBoundary w) : w = v := by
    have he := (K.mem_interiorVertices w).mpr hw
    rwa [hv, Finset.mem_singleton] at he
  have hdegree := hreg.1 v hvint
  have hfive : 5 ≤ K.boundaryVertices.card := by
    rw [← hdegree]
    change (Finset.univ.filter fun d => K.tail d = v).card ≤ _
    refine Finset.card_le_card_of_injOn (fun d => K.tail (K.reverse d)) ?_ ?_
    · intro d hd
      apply (K.mem_boundaryVertices _).mpr
      by_contra h
      exact K.endpoints_ne d ((Finset.mem_filter.mp hd).2.trans (only_v h).symm)
    · intro d hd e he h
      exact K.unique_dart (Prod.ext
        ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm) h)
  have low (u : V) (hu : K.OnBoundary u) : Low K u := by
    have hone : (spokesAt K u).card ≤ 1 := by
      rw [spokesAt_eq K u hu]
      refine Finset.card_le_one.mpr fun d hd e he => ?_
      obtain ⟨_, hdu, hdv⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, heu, hev⟩ := Finset.mem_filter.mp he
      exact K.unique_dart (Prod.ext (hdu.trans heu.symm) ((only_v hdv).trans (only_v hev).symm))
    have := rim_spoke_lower K hch hu
    exact ⟨hu, by omega⟩
  obtain ⟨a, ha⟩ := K.outer_nonempty
  let u := K.tail a
  let S : Finset V := {u, K.tail (K.reverse a), K.tail (K.next.symm a)}
  have hS : S.card < K.boundaryVertices.card := lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  refine ⟨u, w, low u ⟨a, rfl, ha⟩, low w ((K.mem_boundaryVertices w).mp hw), ?_, ?_⟩
  · intro he
    exact hn (by simp [S, he])
  · rintro (⟨d, hf, hd, hr⟩ | ⟨d, hf, hd, hr⟩)
    · have he := K.face_simple d a (hf.trans ha.symm) hd
      exact hn (by simp [S, ← hr, he])
    · have he := K.face_simple (K.next d) a ((K.face_next d).trans (hf.trans ha.symm))
        ((K.facial_step d).trans hr)
      have hp : d = K.next.symm a := K.next.injective (he.trans (K.next.apply_symm_apply _).symm)
      exact hn (by simp [S, ← hd, hp])

/-- An edge spanning an interval in a noncrossing ordered graph cuts off
a vertex whose only possible neighbors are its immediate neighbors in the
order. Choose a shortest edge spanning an interval within the given one. -/
theorem ear_between (E : ℕ → ℕ → Prop) (hsymm : ∀ ⦃x y⦄, E x y → E y x)
    (hcross : ∀ ⦃a b c d⦄, a < b → b < c → c < d → E a c → ¬ E b d)
    {a b : ℕ} (hab : a + 1 < b) (hedge : E a b) :
    ∃ v, a < v ∧ v < b ∧ ∀ w, w ≠ v → E v w → w + 1 = v ∨ v + 1 = w := by
  let P (n : ℕ) := ∃ x y, a ≤ x ∧ y ≤ b ∧ x + 1 < y ∧ E x y ∧ y - x = n
  have hex : ∃ n, P n := ⟨b - a, a, b, le_rfl, le_rfl, hab, hedge, rfl⟩
  obtain ⟨i, j, hai, hjb, hij, hej, hspan⟩ := Nat.find_spec hex
  refine ⟨i + 1, by omega, by omega, fun w hw hE => ?_⟩
  by_cases hwi : w < i
  · exact (hcross hwi (by omega) hij (hsymm hE) hej).elim
  by_cases hjw : j < w
  · exact (hcross (by omega : i < i + 1) hij hjw hej hE).elim
  by_contra! h
  have hm : Nat.find hex ≤ w - (i + 1) :=
    Nat.find_min' hex ⟨i + 1, w, by omega, by omega, by omega, hE, rfl⟩
  omega

end Pentagulation.Hand
