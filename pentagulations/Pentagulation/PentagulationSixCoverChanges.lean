import Pentagulation.PentagulationHandWord

/-!
# A transition bound for a spoke word

Choose a visible neighbour of an invisible vertex as the start of a
period, and include the repeated start at the end. Charge a change of
letter to the departing letter if this is its last occurrence. Otherwise
the arriving letter is new by nonalternation. If the arriving letter is
a neighbour of the invisible vertex, the departing letter must be the
start, by separation through that vertex. This exception occurs at most
once. The resulting bound also works for a larger set of letters with
the same separation property.
-/
namespace Pentagulation.Six.Cover.Changes
open Hand.Word Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (W : SpokeWord V)

/-- The visible letters in S cannot be separated by two copies of a
different letter. -/
def Together (S : Finset V) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l < i + W.N →
    W.L i = W.L k → W.L j ≠ W.L i → W.L l ≠ W.L i →
    W.L j ∈ S → W.L l ∈ S → False

def changeAt (i : ℕ) := W.L i ≠ W.L (i+1)
noncomputable def changes := ((range W.N).filter (changeAt W)).card

-- The window identity follows the private SpokeWord.window proof.
theorem window (P : ℕ → Prop) [DecidablePred P] (hp : ∀ t, P (t + W.N) ↔ P t) (a : ℕ) :
    ((Ico a (a + W.N)).filter P).card = ((range W.N).filter P).card := by
  let f := fun t => if P t then 1 else 0
  rw [card_filter, card_filter]
  change ∑ i ∈ Ico a (a + W.N), f i = ∑ i ∈ range W.N, f i
  apply Nat.add_left_cancel (n := ∑ i ∈ range a, f i)
  rw [sum_range_add_sum_Ico f (show a ≤ a + W.N by omega), Nat.add_comm a W.N, sum_range_add, add_comm]
  simp only [f, Nat.add_comm W.N, hp]

theorem periodic (i : ℕ) : changeAt W (i + W.N) ↔ changeAt W i := by
  unfold changeAt
  rw [show i + W.N + 1 = i + 1 + W.N by omega, W.periodic, W.periodic]

theorem length_le : W.N ≤ 2 * changes W + W.midCount := by
  let A := (range W.N).filter (changeAt W)
  let B := (range W.N).filter fun i => changeAt W (i+1)
  let M := (range W.N).filter W.Mid
  have hs : range W.N ⊆ A ∪ B ∪ M := by
    intro i hi
    by_cases h : changeAt W i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi, h⟩))
    by_cases g : changeAt W (i+1)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi, g⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi, not_not.mp h, not_not.mp g⟩)
  have hb : B.card = A.card := by
    rw [show A.card = _ from (window W _ (periodic W) 1).symm]
    refine card_bij' (fun i _ => i + 1) (fun j _ => j - 1) ?_ ?_ (fun _ _ => rfl) ?_
    · intro i hi
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      rw [mem_range] at hi
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), h⟩
    · intro j hj
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      obtain ⟨hl, hr⟩ := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hl]⟩
    · intro j hj
      exact Nat.sub_add_cancel (mem_Ico.mp (mem_filter.mp hj).1).1
  have hc := card_le_card hs
  rw [card_range] at hc
  have := card_union_le A B
  have := card_union_le (A ∪ B) M
  change _ ≤ 2 * A.card + M.card
  omega

/-- Two changes arriving at the same letter cannot both have a later
occurrence of the departing letter in this window. -/
theorem new_arrival {a i j k : ℕ} (hi : a ≤ i) (hij : i < j)
    (hj : j < k) (hk : k ≤ a + W.N) (ej : W.L j = W.L k)
    (cj : changeAt W j) (e : W.L (i+1) = W.L (j+1)) : False := by
  have hin : i+1 < j := by
    by_contra! h
    exact cj ((congrArg W.L (show j = i+1 by omega)).trans e)
  have hkn : j+1 < k := lt_of_le_of_ne hj (fun h => cj (by rwa [h]))
  have hk' : k < i+1 + W.N := by omega
  have ne : W.L j ≠ W.L (i+1) := by rw [e]; exact cj
  have ne' : W.L k ≠ W.L (j+1) := by rw [← ej]; exact cj
  apply W.sep _ _ _ _ hin (by omega : j < j+1) hkn hk' (.inl e) ne cj
    (by rw [e]; exact ne') ne'
  rw [ej]

def Returns (a i : ℕ) := ∃ k, i < k ∧ k ≤ a + W.N ∧ W.L i = W.L k

theorem bound (S U : Finset V) (hS : Together W S) (hall : ∀ i, W.L i ∈ U)
    (a : ℕ) (ha : W.L a ∈ S) :
    changes W ≤ U.card + (U \ S).card := by
  let X := (Ico a (a+W.N)).filter (changeAt W)
  let A := X.filter (fun i => ¬ Returns W a i)
  let B := X.filter (fun i => Returns W a i ∧ W.L (i+1) ∉ S)
  let C := X.filter (fun i => Returns W a i ∧ W.L (i+1) ∈ S)
  have spec {i : ℕ} (hi : i ∈ X) : (a ≤ i ∧ i < a+W.N) ∧ changeAt W i :=
    ⟨mem_Ico.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hx : X ⊆ A ∪ B ∪ C := by
    intro i hi
    simp only [A,B,C,mem_union,mem_filter,hi,true_and]
    tauto
  have hA : A.card ≤ (U.erase (W.L a)).card := by
    apply card_le_card_of_injOn W.L
    · intro i hi
      obtain ⟨hi, hn⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun e => hn ⟨a+W.N, (spec hi).1.2, le_rfl,
        e.trans (W.periodic _).symm⟩, hall _⟩
    · intro i hi j hj e
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨hj, hj'⟩ := mem_filter.mp hj
      exact le_antisymm (le_of_not_gt fun h => hj' ⟨_,h,(spec hi).1.2.le,e.symm⟩)
        (le_of_not_gt fun h => hi' ⟨_,h,(spec hj).1.2.le,e⟩)
  have hB : B.card ≤ (U \ S).card := by
    apply card_le_card_of_injOn (fun i => W.L (i+1))
    · exact fun i hi => mem_sdiff.mpr ⟨hall _, (mem_filter.mp hi).2.2⟩
    · intro i hi j hj e
      obtain ⟨hi, ⟨k, hik, hk, ek⟩, _⟩ := mem_filter.mp hi
      obtain ⟨hj, ⟨l, hjl, hl, el⟩, _⟩ := mem_filter.mp hj
      exact le_antisymm
        (le_of_not_gt fun h => new_arrival W (spec hj).1.1 h hik hk ek (spec hi).2 e.symm)
        (le_of_not_gt fun h => new_arrival W (spec hi).1.1 h hjl hl el (spec hj).2 e)
  have base {i : ℕ} (hi : i ∈ C) : W.L i = W.L a := by
    obtain ⟨hi, ⟨k, hik, hk, ek⟩, hs⟩ := mem_filter.mp hi
    obtain ⟨⟨hai,_⟩, hc⟩ := spec hi
    by_contra h
    have hai' : a < i := lt_of_le_of_ne hai (by rintro rfl; contradiction)
    have hki : i+1 < k := lt_of_le_of_ne hik (fun e => hc (by rwa [e]))
    have hk' : k < a+W.N := lt_of_le_of_ne hk (fun e => h (by rw [ek,e,W.periodic]))
    exact hS i (i+1) k (a+W.N) (by omega) hki hk' (by omega) ek (Ne.symm hc)
      (by rw [W.periodic]; exact Ne.symm h) hs (by rwa [W.periodic])
  have once {i j : ℕ} (hi : i ∈ C) (hj : j ∈ C) (hij : i < j) : False := by
    obtain ⟨⟨hai, _⟩, ci⟩ := spec (mem_filter.mp hi).1
    obtain ⟨⟨_, hjn⟩, cj⟩ := spec (mem_filter.mp hj).1
    have eq := (base hi).trans (base hj).symm
    have hlt : i+1 < j := lt_of_le_of_ne hij (fun e => ci (by rwa [e]))
    have he : j+1 < a+W.N := lt_of_le_of_ne hjn (fun e => cj (by rw [e,W.periodic]; exact base hj))
    exact hS i (i+1) j (j+1) (by omega) hlt (by omega) (by omega) eq (Ne.symm ci)
      (by rw [eq]; exact Ne.symm cj) (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  have hC : C.card ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    le_antisymm (le_of_not_gt (once hj hi)) (le_of_not_gt (once hi hj))
  have := card_le_card hx
  have := card_union_le A B
  have := card_union_le (A ∪ B) C
  rw [card_erase_of_mem (hall a)] at hA
  have := card_pos.mpr (show U.Nonempty from ⟨_, hall a⟩)
  have he : X.card = changes W := window W _ (periodic W) _
  omega


variable {W}
def Away (W : SpokeWord V) (x : V) :=
  Relation.ReflTransGen (fun u v => u ≠ x ∧ v ≠ x ∧ W.adj u v)

theorem away_symm {x y z : V} (h : Away W x y z) : Away W x z y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.2.1,e.1,W.adj_symm e.2.2⟩ ih

theorem together_of_paths {S : Finset V} {z : V}
    (paths : ∀ i y, y ∈ S → y ≠ W.L i → Away W (W.L i) y z) : Together W S := by
  intro i j k l ij jk kl li e hj hl sj sl
  have h := Relation.ReflTransGen.trans (paths i _ sj hj) (away_symm (paths i _ sl hl))
  apply W.sep i j k l ij jk kl li (Or.inl e) hj (by rwa [← e]) hl (by rwa [← e])
  exact Relation.ReflTransGen.mono (fun _ _ g =>
    ⟨g.1, by rw [← e]; exact g.1, g.2.1, by rw [← e]; exact g.2.1, g.2.2⟩) _ _ h

variable (W)
noncomputable def star (z : V) := W.interior.filter (W.adj z)

theorem star_together {z : V} (h : ∀ i, W.L i ≠ z) : Together W (star W z) :=
  together_of_paths (z := z) (fun i _ hy hn =>
    .single ⟨hn,(h i).symm,W.adj_symm (mem_filter.mp hy).2⟩)

theorem star_size {z : V} (hz : z ∈ W.interior) (h : ∀ i, W.L i ≠ z) :
    (star W z).card = 5 ∧ star W z ⊆ W.interior.erase z := by
  have hd := W.degree z hz
  rw [filter_eq_empty_iff.mpr (fun i _ => h i), card_empty, zero_add] at hd
  refine ⟨hd, fun x hx => mem_erase.mpr ⟨?_, (mem_filter.mp hx).1⟩⟩
  rintro rfl
  exact W.adj_irrefl _ (mem_filter.mp hx).2

/-- For seven or eight interiors this gives respectively 16 and 20 spokes. -/
theorem coarse {z : V} (hz : z ∈ W.interior) (h : ∀ i, W.L i ≠ z)
    (hj : W.interior.card ≤ 8) (hm : W.midCount ≤ 2) :
    W.N + 12 ≤ 4 * W.interior.card := by
  let U := W.interior.erase z
  have hu : U.card = W.interior.card - 1 := card_erase_of_mem hz
  have hall (i : ℕ) : W.L i ∈ U := mem_erase.mpr ⟨h i, W.label_interior _⟩
  obtain ⟨hs, hsub⟩ := star_size W hz h
  have hd : (U \ star W z).card + 5 = U.card := by
    rw [← hs]; exact card_sdiff_add_card_eq_card hsub
  by_cases he : ∃ a, W.L a ∈ star W z
  · obtain ⟨a, ha⟩ := he
    have := bound W _ U (star_together W h) hall a ha
    have := length_le W
    omega
  · push Not at he
    have ht : W.N ≤ (U \ star W z).card * 5 := by
      calc
        W.N = ∑ x ∈ U \ star W z, ((range W.N).filter (fun i => W.L i = x)).card := by
          rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
            (fun i _ => mem_sdiff.mpr ⟨hall i, he i⟩), card_range]
        _ ≤ ∑ _x ∈ U \ star W z, 5 := by
          refine sum_le_sum fun x hx => ?_
          have := W.degree x (mem_erase.mp (mem_sdiff.mp hx).1).2
          omega
        _ = _ := by rw [sum_const, smul_eq_mul]
    omega


/-- If every other visible letter lies in one connected part after
removing y, only the last two occurrences of y can fail to start triples. -/
theorem run_le (S : Finset V) (hs : Together W S) (y : V)
    (hall : ∀ i, W.L i ≠ y → W.L i ∈ S) :
    ((range W.N).filter fun i => W.L i = y).card ≤ 2 + W.midCount := by
  let last (i : ℕ) := W.L i = y ∧ W.L (i+1) ≠ y
  have once (i j : ℕ) (hi : last i) (hj : last j)
      (hij : i < j) (hji : j < i + W.N) : False := by
    have hj' : i+1 < j := lt_of_le_of_ne hij (fun e => hi.2 (by rw [e,hj.1]))
    have hi' : j+1 < i + W.N := lt_of_le_of_ne hji (fun e =>
      hj.2 (by rw [e,W.periodic,hi.1]))
    exact hs i (i+1) j (j+1) (by omega) hj' (by omega) hi' (hi.1.trans hj.1.symm)
      (by rw [hi.1]; exact hi.2) (by rw [hi.1]; exact hj.2) (hall _ hi.2) (hall _ hj.2)
  let X := (range W.N).filter fun i => W.L i = y
  let A := (range W.N).filter last
  let B := (range W.N).filter fun i => last (i+1)
  let M := (range W.N).filter W.Mid
  have aux (k : ℕ) : ((range W.N).filter fun i => last (i+k)).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact (once _ _ hi' hj' (by omega) (by omega)).elim
    · exact h
    · exact (once _ _ hj' hi' (by omega) (by omega)).elim
  have hsub : X ⊆ A ∪ B ∪ M := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    by_cases h₁ : W.L (i+1) = y
    · by_cases h₂ : W.L (i+2) = y
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, he.trans h₁.symm, h₁.trans h₂.symm⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h₁,h₂⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,he,h₁⟩))
  have ha : A.card ≤ 1 := aux 0
  have hb : B.card ≤ 1 := aux 1
  have := card_le_card hsub
  have := card_union_le A B
  have := card_union_le (A ∪ B) M
  change X.card ≤ 2 + M.card
  omega

theorem seven {z : V} (hz : z ∈ W.interior) (h : ∀ i, W.L i ≠ z)
    (hj : W.interior.card = 7) (hm : W.midCount ≤ 1) : W.N ≤ 13 := by
  let U := W.interior.erase z
  have hu : U.card = 6 := by rw [show U = W.interior.erase z from rfl, card_erase_of_mem hz, hj]
  have hall (i : ℕ) : W.L i ∈ U := mem_erase.mpr ⟨h i, W.label_interior _⟩
  obtain ⟨hs, hsub⟩ := star_size W hz h
  have hd : (U \ star W z).card = 1 := by rw [card_sdiff_of_subset hsub,hu,hs]
  obtain ⟨y, hy⟩ := card_eq_one.mp hd
  have hy' : y ∈ U \ star W z := by simp [hy]
  have other (x) (hx : x ∈ U) (hne : x ≠ y) : x ∈ star W z := by
    by_contra hn
    have he := mem_sdiff.mpr ⟨hx, hn⟩
    rw [hy, mem_singleton] at he
    exact hne he
  have cnt := run_le W _ (star_together W h) y (fun i => other _ (hall i))
  have hdeg := W.degree y (mem_erase.mp (mem_sdiff.mp hy').1).2
  have paths (i : ℕ) (x : V) (hx : x ∈ U) (hne : x ≠ W.L i) : Away W (W.L i) x z := by
    by_cases he : x = y
    · subst x
      have hn : ¬W.adj z y := fun g => (mem_sdiff.mp hy').2
        (mem_filter.mpr ⟨(mem_erase.mp hx).2,g⟩)
      have hlt : 1 < (W.interior.filter (W.adj y)).card := by omega
      obtain ⟨u,hu',v,hv',he⟩ := one_lt_card.mp hlt
      obtain ⟨t, ht, ht'⟩ : ∃ t ∈ W.interior.filter (W.adj y), t ≠ W.L i := by
        by_cases he' : u = W.L i
        · exact ⟨v,hv',fun g => he (he'.trans g.symm)⟩
        · exact ⟨u,hu',he'⟩
      obtain ⟨hti, hyt⟩ := mem_filter.mp ht
      have htz : t ≠ z := by rintro rfl; exact hn (W.adj_symm hyt)
      have hty : t ≠ y := by rintro rfl; exact W.adj_irrefl _ hyt
      have hzt := (mem_filter.mp (other t (mem_erase.mpr ⟨htz,hti⟩) hty)).2
      exact .tail (.single ⟨hne,ht',hyt⟩) ⟨ht',(h i).symm,W.adj_symm hzt⟩
    · exact .single ⟨hne,(h i).symm,W.adj_symm (mem_filter.mp (other x hx he)).2⟩
  have hc := bound W U U (together_of_paths paths) hall 0 (hall 0)
  simp [hu] at hc
  have := length_le W
  omega

end Pentagulation.Six.Cover.Changes
