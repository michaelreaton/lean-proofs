import Watson.WatsonRecovery
import Watson.WatsonFourth

/-!
# The threshold for separating the one-wildcard layer

With n = d+1 ≥ 3 vertices and k = m+1 ≥ 1 coordinates, the layer has
k n^(k-1) rows. Below k = n even the Boolean rank is the entire row
count. From k = n onward the Boolean rank, binary rank and row count
are strictly increasing in that order. The statement about this layer
does not impose a lower bound of the full row count on the whole power.
For that full matrix we prove a strict upper bound from k = n onward.
-/
namespace Watson
open Fintype
open scoped Classical
namespace Cover

private lemma three (m : ℕ) (hm : 2 ≤ m) : 2^(m+1) < 3^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ 2, pow_succ 3]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide))
      (Nat.mul_le_mul_left _ (by decide))

theorem classification (m d : ℕ) (hd : 2 ≤ d) :
    IsLeast {n | HasCover (layer m d) n} (min (m+1) d * (d+1)^m) ∧
    (m < d → binaryRank (layer m d) = (m+1) * (d+1)^m) ∧
    (d ≤ m → d * (d+1)^m < binaryRank (layer m d) ∧
      binaryRank (layer m d) < (m+1) * (d+1)^m) := by
  refine ⟨exact_cover m d hd,?_,?_⟩
  · intro h
    apply le_antisymm
    · apply rank_le
      refine ⟨Row m d,inferInstance,fun q r => q = r,layer m d,?_,?_,?_⟩
      · simp [Row]
      · rintro q r e rfl he
        exact he
      · exact fun r e he => ⟨r,⟨rfl,he⟩,fun _ hj => hj.1⟩
    · exact le_of_not_gt (fun hh => Nat.not_le_of_gt h ((partition_cutoff m d hd).mp hh))
  · intro h
    by_cases he : d = 2
    · subst d
      refine ⟨?_,(partition_cutoff m 2 hd).mpr h⟩
      have hb := recovery_bound m 2 hd
      change 3^(m+1) ≤ binaryRank (layer m 2) + 2^(m+1) at hb
      rw [pow_succ 3] at hb
      change 2 * 3^m < binaryRank (layer m 2)
      have := three m h
      omega
    · exact (separation m d (by omega) h).2

end Cover

/-- The entire augmented incidence matrix of every loopless multigraph
on n vertices admits a strict saving over the row count from power n on.
Here n and the exponent are positive. The saving is below the row count
`(n+1)^k`, not below `binaryRank G.inc ^ k`: for a multigraph whose
augmented incidence matrix has binary rank below n+1 this says nothing
about multiplicativity. -/
theorem Edges.drop [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Edges V C) (m : ℕ) (hk : card V ≤ m+1) :
    binaryRank (power G.inc (m+1)) < (card V + 1)^(m+1) := by
  classical
  let z : Fin (m+1) → V := fun _ => Classical.arbitrary V
  have hb := rank_le (G.shifted {z} (by
    intro e u v hu hv _ _
    have eu : u = z := hu
    have ev : v = z := hv
    rw [eu,ev]))
  have hs := Edges.count_layer (V := V) m
  have hc : card (↥({z} : Set (Fin (m+1) → V))) = 1 :=
    card_subtype_eq z
  rw [hc] at hb
  have ha : card V ^ (m+1) ≤ (m+1)*card V^m := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ hk
  have hu : card {r : Fin (m+1) → Option V // Edges.single r} ≤ (card V+1)^(m+1) := by
    simpa only [card_fun,card_fin,card_option] using
      (card_subtype_le (Edges.single (V := V) (k := m+1)))
  have hp : 0 < card V ^ (m+1) := Nat.pow_pos card_pos
  omega

#print axioms Cover.classification
#print axioms Edges.drop
#print axioms watson_drop
end Watson
