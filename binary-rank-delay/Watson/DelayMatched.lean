import Watson.DelayOverlap

/-!
# Equal-sized matrices with identical initial rank sequences

One matrix has multiplicative binary rank forever. The other first
departs at a prescribed m. They have the same number of ones.
-/

namespace Watson.Delay.Pair
open Fintype
open scoped Classical
variable {V : Type} [Fintype V]

theorem match_rank (m : ℕ) (hm : 2 ≤ m) (p : Four V)
    (hn : 2 * Mixed.length (m*m) ≤ card V) :
    ∃ b ≤ card V, let A := power (lift (orig V)) b
                  let B := power (lift (change p)) b
                  binaryRank A = binaryRank B ∧ onset A m ∧
                    ∀ k, binaryRank (power B k) = binaryRank B ^ k := by
  obtain ⟨b,hbd,_,hbase,he,hl⟩ := Mixed.symmetric_spectrum V m hm hn
  have hr : binaryRank (Mixed.square V) = (card V+1)^2 := by
    have h1 := Mixed.exact_rank V 1 ((Nat.mul_le_mul_left 2
      (Mixed.length_mono (show 1 ≤ m*m from Nat.mul_pos (by omega) (by omega)))).trans hn)
    simpa only [one,pow_one] using h1
  have eq (k : ℕ) : binaryRank (power (power (lift (orig V)) b) k) =
      binaryRank (power (power (Mixed.square V) b) k) := by
    rw [regroup,regroup,orig_rank]
  refine ⟨b,hbd,?_,⟨?_,?_⟩,?_⟩
  · rw [orig_rank,hbase,hr,comp_rank]
  · intro k hk
    rw [eq,he k hk,orig_rank]
  · intro k hk
    rw [eq,orig_rank]
    exact hl k hk
  · intro k
    rw [regroup,comp_rank,comp_rank,mul_comm k b,pow_mul _ b k]

theorem matched (m N : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (A B : X → X → Prop),
      symmetric A ∧ symmetric B ∧ commonNeighbor A ∧ commonNeighbor B ∧
      Function.Injective A ∧ Function.Injective B ∧ card (Supp A) = card (Supp B) ∧
      close N A B ∧ binaryRank A = binaryRank B ∧ onset A m ∧
      ∀ k, binaryRank (power B k) = binaryRank B ^ k := by
  let n := 2 * Mixed.length (m*m) + 4 + 8*N
  let V := Fin n
  have hv : 4 ≤ n := by unfold n; omega
  have ne {x y : Fin n} (h : x.val ≠ y.val) : x ≠ y := fun e => h (congrArg Fin.val e)
  let p : Four V :=
    ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,
      ne (by decide : (0:ℕ) ≠ 1), ne (by decide : (0:ℕ) ≠ 2), ne (by decide : (0:ℕ) ≠ 3),
      ne (by decide : (1:ℕ) ≠ 2), ne (by decide : (1:ℕ) ≠ 3), ne (by decide : (2:ℕ) ≠ 3)⟩
  have hn : 2 * Mixed.length (m*m) ≤ card V := by rw [show card V = n from card_fin n]; unfold n; omega
  have hc : 3 ≤ card V := by rw [show card V = n from card_fin n]; omega
  obtain ⟨b,hbd,he,ha,hb⟩ := match_rank m hm p hn
  refine ⟨Fin b → Point V,inferInstance,⟨fun _ => (none,blank p)⟩,
    power (lift (orig V)) b,power (lift (change p)) b,sym _ _,sym _ _,
    common_power (orig_common V) _,common_power (comp_common p) _,
    pow_inj _ (orig_inj hc) (orig_common V) _,pow_inj _ (comp_inj p) (comp_common p) _,
    ?_,overlap p b N hbd (by rw [show card V = n from card_fin n]; unfold n; omega),he,ha,hb⟩
  rw [power_count,power_count,equinumerous p]

#print axioms matched
end Watson.Delay.Pair
