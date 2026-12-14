import Watson.DelayCharge

/-!
# Full binary rank of all sufficiently wide complete incidence powers

The bound treats every partition, with no condition on how rows are mixed.
Even the structure of a partition attaining the row count is constrained:
for a slightly larger alphabet every rectangle can be labelled by one
of its rows, bijectively, and contains only erasures of that row.
-/

namespace Watson.Delay
open Fintype Owners
open scoped Classical
variable {V Q : Type} [Fintype V] [Fintype Q] {k t : ℕ}
variable {R : Q → Row V k → Prop} {C : Q → Col V k → Prop}

lemma Owners.balance (P : Owners R C t) :
    card (Row V k) + card P.Extra = card Q + card (High R C t) := by
  let L := {r // low R C t r}
  let A := {q // P.assigned q}
  let f : L → A := fun r => ⟨P.pick r.val,r.val,r.property,rfl⟩
  have he : card L = card A := by
    apply card_of_bijective (f := f)
    constructor
    · exact fun r s h => Subtype.ext (P.inj r.property s.property (congrArg Subtype.val h))
    · rintro ⟨q,r,hr,rfl⟩
      exact ⟨⟨r,hr⟩,rfl⟩
  have h1 : card P.Extra = card Q - card A := card_subtype_compl P.assigned
  have h2 : card (High R C t) = card (Row V k) - card L := card_subtype_compl (low R C t)
  have h3 : card L ≤ card (Row V k) := card_subtype_le _
  have h4 : card A ≤ card Q := card_subtype_le _
  omega

def width (k : ℕ) := 2 * (2^k + 5^k) + 2

theorem full_lower (hp : Partition entry Q R C) (hn : width k ≤ card V) :
    card (Row V k) ≤ card Q := by
  obtain ⟨P⟩ := assign R C hp (t := 2^k + 5^k) hn
  have hc := P.counting hp hn
  rw [Nat.mul_add, Nat.add_le_add_iff_left] at hc
  have he := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by decide))
  have := P.balance
  omega

theorem full_rank (V : Type) [Fintype V] (k : ℕ) (hn : width k ≤ card V) :
    binaryRank (power (graph V).inc k) = (card V + 1)^k := by
  have hcard : card (Row V k) = (card V + 1)^k := by simp [Row]
  rw [← hcard]
  apply le_antisymm
  · apply rank_le
    refine ⟨Row V k,inferInstance,fun q r => q = r,entry,le_rfl,?_,?_⟩
    · rintro q r c rfl h
      exact h
    · exact fun r c h => ⟨r,⟨rfl,h⟩,fun _ h => h.1⟩
  · obtain ⟨ι,fi,A,B,h,hp⟩ := rank_attained (power (graph V).inc k)
    exact (full_lower hp hn).trans h

theorem rigidity (hp : Partition entry Q R C) (hn : width k + 2 ≤ card V)
    (hq : card Q ≤ card (Row V k)) :
    ∃ p : Row V k ≃ Q, ∀ r, (R (p r) r ∧ ∃ c, C (p r) c) ∧
      ∀ s, R (p r) s → sub s r := by
  let t := 2^k + 5^k + 1
  have h : 2*t + 2 ≤ card V := by unfold t; unfold width at hn; omega
  obtain ⟨P⟩ := assign R C hp h
  have hb := P.balance
  have hx : card P.Extra ≤ card (High R C t) := by omega
  have hc := P.counting hp h
  have he := Nat.mul_le_mul_right (5^k) hx
  unfold t at hc
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hc
  have hz : card (High R C t) = 0 := by unfold t at *; omega
  have hl (r : Row V k) : low R C t r := by
    by_contra hr
    have : 0 < card (High R C t) := card_pos_iff.mpr ⟨⟨r,hr⟩⟩
    omega
  have inj : Function.Injective P.pick := fun r s => P.inj (hl r) (hl s)
  have bij := (bijective_iff_injective_and_card P.pick).mpr ⟨inj,by omega⟩
  exact ⟨Equiv.ofBijective _ bij,fun r => ⟨P.incident r (hl r),P.erased r (hl r)⟩⟩

#print axioms full_rank
#print axioms rigidity
end Watson.Delay
