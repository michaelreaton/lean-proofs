import Watson.DelayMatched
import Watson.DelayRatio

/-!
# Identical initial binary ranks, then exponential divergence

For any m ≥ 2 two graphs on the same vertices have the same number of
edges and distinct open neighborhoods within each graph. Every pair
of vertices has a common neighbor. These properties hold in all positive
direct powers. The binary ranks of their adjacency matrices agree at
every power below m. One is multiplicative forever. The other's first
loss occurs exactly at m, and the ratio separates exponentially.

For positive N the fraction of edges of the first graph missing from
the second is at most 1/N. D sets a lower bound on the absolute discrepancy from the very first
loss. The block length b in the ratio bound may depend on the graphs.
Here a support counts ordered adjacent pairs. Binary rank concerns
disjoint rectangles of the entire zero-one adjacency matrix.
-/
namespace Watson.Delay.Pair
open Fintype
open scoped Classical

private abbrev Tag (D : ℕ) := Fin (D+1) → Fin 3

private def pattern (D : ℕ) : Tag D → Tag D → Prop :=
  power (fun i j : Fin 3 => i ≠ j) (D+1)

private lemma fool_tags (D : ℕ) :
    fullFool (pattern D) (fun x i => x i + 1) :=
  ⟨fun _ _ => triangle.1 _,fun _ _ h g => funext fun i => triangle.2 _ _ (h i) (g i)⟩

private lemma tag_size (D : ℕ) : D < card (Tag D) := by
  simp only [Tag,card_fun,card_fin]
  induction D with
  | zero => decide
  | succ D ih => rw [pow_succ 3 (D+1)]; omega

private def decorate {X : Type} (D : ℕ) {A : X → X → Prop} (hs : symmetric A) :
    SimpleGraph (Tag D × X) where
  Adj := tensor (pattern D) A
  symm := ⟨fun _ _ h => ⟨fun i => (h.1 i).symm,(hs _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 0 rfl⟩

private lemma regularity {X : Type} (D : ℕ) {A : X → X → Prop}
    (hs : symmetric A) (hc : commonNeighbor A) (hi : Function.Injective A) (k : ℕ) :
    Function.Injective (power (decorate D hs).Adj k) ∧
      commonNeighbor (power (decorate D hs).Adj k) := by
  have t : commonNeighbor (pattern D) := common_power common_three _
  have ht : Function.Injective (pattern D) := pow_inj _ (color_inj _) common_three _
  have h := common_tensor t hc
  exact ⟨pow_inj _ (inj_tensor ht hi (hasNeighbor t) (hasNeighbor hc)) h k,common_power h k⟩

theorem matched_graphs (m D N : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G H : SimpleGraph X),
      (∀ k, Function.Injective (power G.Adj k) ∧ Function.Injective (power H.Adj k) ∧
        commonNeighbor (power G.Adj k) ∧ commonNeighbor (power H.Adj k) ∧
        card (Supp (power G.Adj k)) = card (Supp (power H.Adj k))) ∧
      close N G.Adj H.Adj ∧ binaryRank G.Adj = binaryRank H.Adj ∧
      (∀ k, binaryRank (power H.Adj k) = binaryRank H.Adj ^ k) ∧
      (∀ k < m, binaryRank (power G.Adj k) = binaryRank (power H.Adj k)) ∧
      (∀ k ≥ m, binaryRank (power G.Adj k) + D^k < binaryRank (power H.Adj k)) ∧
      ∃ b > 0, ∀ t k : ℕ, b*t ≤ k →
        2^t * binaryRank (power G.Adj k) ≤ binaryRank (power H.Adj k) := by
  obtain ⟨X,fx,nx,A,B,sa,sb,ca,cb,ia,ib,mass,over,rank,ha,hb⟩ := matched m N hm
  let G := decorate D sa
  let H := decorate D sb
  have ta : G.Adj = tensor (pattern D) A := rfl
  have tb : H.Adj = tensor (pattern D) B := rfl
  have er : binaryRank G.Adj = binaryRank H.Adj := by
    rw [ta,tb,factor (fool_tags D),factor (fool_tags D),rank]
  have eh (k : ℕ) : binaryRank (power H.Adj k) = binaryRank H.Adj ^ k := by
    rw [tb,factor_power (fool_tags D),factor (fool_tags D),hb,mul_pow]
  have hg : onset G.Adj m := preserve (fool_tags D) ha
  refine ⟨Tag D × X,inferInstance,inferInstance,G,H,?_,tensor_close (pattern D) over,er,eh,?_,?_,?_⟩
  · intro k
    obtain ⟨ig,cg⟩ := regularity D sa ca ia k
    obtain ⟨ih,ch⟩ := regularity D sb cb ib k
    refine ⟨ig,ih,cg,ch,?_⟩
    rw [power_count,power_count,ta,tb,tensor_count,tensor_count,mass]
  · intro k hk
    rw [hg.1 k hk,eh,er]
  · intro k hk
    rw [ta,tb,factor_power (fool_tags D),factor_power (fool_tags D),hb,← rank]
    have hl := Nat.mul_le_mul_left (card (Tag D)^k) (Nat.succ_le_of_lt (ha.2 k hk))
    rw [Nat.mul_succ] at hl
    exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.pow_lt_pow_left (tag_size D)
      (by omega : k ≠ 0)) _) hl
  · obtain ⟨b,h0,h⟩ := ratio G.Adj (by omega : 0 < m) (hg.2 m le_rfl)
    exact ⟨b,h0,fun t k hk => by rw [eh,← er]; exact h t k hk⟩

#print axioms matched_graphs
end Watson.Delay.Pair
