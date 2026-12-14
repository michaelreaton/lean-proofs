import Pentagulation.PentagulationSixWord
import Pentagulation.PentagulationHandGaps
import Pentagulation.PentagulationSixStatement

/-!
# The opened disk of a minimum pentagulation has a chord (`n ≥ 19`)

First step of the classification. For a minimum pentagulation (`p = n + 14`) the opened dual disk
has `D + s = 4`, so at most fourteen interior vertices, every rim vertex of
degree at least four, and `n + s` rim vertices. A chordless disk of that kind
has at most `36` spokes (`chordless_word_bound_fourteen`) while every rim
vertex carries at least two, so its rim has at most eighteen vertices
(`chordless_rim_le_eighteen`). Hence for `n ≥ 19` the disk has a chord
(`opened_not_chordless`).
-/

namespace Pentagulation.Six

open Hand LowerBridge LowerBridge.Disk Hand.Geo
open scoped Classical

section Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]

/-- A chordless disk with rim degrees at least four and at most fourteen
interior vertices has at most eighteen rim vertices. -/
theorem chordless_rim_le_eighteen (K : Disk V D F) (hreg : K.Regular) (hch : Chordless K)
    (hdeg : ∀ u, K.OnBoundary u → 4 ≤ K.degree u) (h14 : K.interiorVertices.card ≤ 14) :
    K.boundaryLength ≤ 18 := by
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
  have hb : nS K a₀ ≤ 36 := Word.chordless_word_bound_fourteen (word hreg h₀ hN) hno h14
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

omit [DecidableEq D] in
/-- With rim degrees four or five and `D + s ≤ 4`, at most fourteen interior
vertices. -/
theorem card_interior_le_fourteen (K : Disk V D F) (hreg : K.Regular)
    (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4 ∨ K.degree u = 5)
    (hΔ : K.surplus + (K.boundaryOfDegree 5).card ≤ 4) :
    K.interiorVertices.card ≤ 14 := by
  have he := K.euler_interior_add_four_mul_boundary hreg
  obtain ⟨hb, hs⟩ := K.boundaryLength_eq_four_add_five hdeg
  omega

end Disk

/-- **The opened disk of a minimum pentagulation has a chord** when `n ≥ 19`. -/
theorem opened_not_chordless {n v : ℕ} (hn : 19 ≤ n) (M : SphereMap n (n + 14) v)
    (hc : ThreeConnected M.graph) (hn₃ : 3 ≤ n) :
    ¬ Chordless (M.openedDisk hc hn₃) := by
  intro hch
  have hdeg : ∀ x, (M.openedDisk hc hn₃).OnBoundary x →
      (M.openedDisk hc hn₃).degree x = 4 ∨ (M.openedDisk hc hn₃).degree x = 5 := by
    intro x _
    obtain ⟨f, hf⟩ := M.openedSide_vert_some hc hn₃ x
    rw [M.openedDisk_degree hc hn₃ x f hf]
    split_ifs <;> simp
  have hfour := M.opened_card_degree_four hc hn₃
  obtain ⟨hm, -⟩ := (M.openedDisk hc hn₃).boundaryLength_eq_four_add_five hdeg
  have hlen := M.opened_boundaryLength hc hn₃
  have hrim := M.card_rimPentagons hc hn₃
  have hsur := M.opened_surplus_add_marked hc hn₃
  have htot := M.sum_dartDegree_sub_three hc
  have hΔ : (M.openedDisk hc hn₃).surplus +
      ((M.openedDisk hc hn₃).boundaryOfDegree 5).card ≤ 4 := by
    omega
  have h14 := card_interior_le_fourteen _ (M.openedDisk_regular hc hn₃) hdeg hΔ
  have h18 := chordless_rim_le_eighteen _ (M.openedDisk_regular hc hn₃) hch
    (fun u hu => by rcases hdeg u hu with h | h <;> omega) h14
  omega

/-- The same for the objects of the count: the opened disk of every minimum
pentagulation of the `n`-gon, `n ≥ 19`, has a chord. -/
theorem PentMap.opened_not_chordless {n : ℕ} (hn : 19 ≤ n) (A : PentMap n (n + 14)) :
    ¬ Chordless (A.map.openedDisk A.threeConnected (by omega)) :=
  Six.opened_not_chordless hn A.map A.threeConnected (by omega)

end Pentagulation.Six
