import Watson.DelayShadow
import Watson.WatsonCapacity

/-!
# Full mixed product bound

For a sufficiently large graph, even the product of the complete
incidence power with its transpose needs a rectangle per block.
The rectangles in this theorem need not have any product structure.
-/
namespace Watson.Delay.Mixed
open Fintype
open scoped Classical
variable {V Q : Type} [Fintype V] [Fintype Q] {k : ℕ} {R C : Side V Q k}

def cost (k : ℕ) := (1 + volume k) * volume k
def length (k : ℕ) := 4 * cap k + 1 + cost k

theorem lower (hp : Partition cross Q R C) (hn : 2 * length k ≤ card V) :
    card (Block V k) ≤ card Q := by
  let L := length k
  let H := {z // ¬hasMain R C z}
  let S := {q // small R C L q}
  let X := {q // extra R C q}
  let P (z : H) (q : S) := touch R C q.val z.val
  have hl : 4*cap k < L := by unfold L length; omega
  have need (z : H) : cost k ≤ card {q // P z q} := by
    have h := demand hp hn (by omega : 0 < L)
      (z := z.val) (fun q h => z.property ⟨q,h⟩)
      (fun q : {q // P z q} => q.val.val) (by
        intro q ht
        by_cases hb : ∃ w, broad R C L q w
        · obtain ⟨w,hw⟩ := hb
          exact .inr ⟨w,hw,fun he => z.property ⟨q,he ▸ hw.1⟩⟩
        · exact .inl ⟨⟨⟨q,hb⟩,ht⟩,rfl⟩)
    unfold length at h
    omega
  have offer (q : S) : card {z // P z q} ≤ volume k := by
    let f : {z // P z q} → {z // shadow R C q.val z} :=
      fun z => ⟨z.val.val,_,z.property,refl _⟩
    have inj : Function.Injective f := by
      intro z w h
      have he : z.val.val = w.val.val := congrArg (fun x : {z // shadow R C q.val z} => x.val) h
      exact Subtype.ext (Subtype.ext he)
    exact (card_le_of_injective _ inj).trans (shadow_size hp q.val)
  have count : card H * cost k ≤ card X * cost k := by
    calc
      _ = ∑ _z : H, cost k := by simp
      _ ≤ ∑ z : H, card {q // P z q} := Finset.sum_le_sum fun z _ => need z
      _ = ∑ q : S, card {z // P z q} := Cover.double_count P
      _ ≤ ∑ _q : S, volume k := Finset.sum_le_sum fun q _ => offer q
      _ = card S * volume k := by simp
      _ ≤ (card X * (1 + volume k)) * volume k :=
        Nat.mul_le_mul_right _ (small_bound hp hn hl)
      _ = _ := Nat.mul_assoc _ _ _
  have hpos : 0 < volume k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hle := Nat.le_of_mul_le_mul_right count (Nat.mul_pos (by omega) hpos)
  have hb := balance (R := R) (C := C)
  unfold H X at hle
  omega

theorem bound (V : Type) [Fintype V] (k : ℕ) (hn : 2 * length k ≤ card V) :
    ((card V + 1)^k)^2 ≤ binaryRank (cross (V := V) (k := k)) := by
  obtain ⟨ι,fi,A,B,hc,hp⟩ := rank_attained (cross (V := V) (k := k))
  simpa [Block,Row,pow_two] using (lower hp hn).trans hc

#print axioms bound
end Watson.Delay.Mixed
