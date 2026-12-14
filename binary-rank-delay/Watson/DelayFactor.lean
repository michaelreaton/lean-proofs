import Watson.DelayPowers
import Mathlib.Data.Fintype.Sigma

/-!
# Tensoring with a full fooling set

Taking the graph product with a single edge or triangle removes loops
while preserving every normalized rank of every power. The proof works
for any factor having a fooling set as large as its row count.
-/
namespace Watson.Delay
open Fintype
open scoped Classical
variable {U X : Type}

def tensor (F : U → U → Prop) (A : X → X → Prop) (x y : U × X) :=
  F x.1 y.1 ∧ A x.2 y.2

def fullFool (F : U → U → Prop) (f : U → U) :=
  (∀ i, F i (f i)) ∧ ∀ i j, F i (f j) → F j (f i) → i = j

variable [Fintype U] [Fintype X] {F : U → U → Prop} {f : U → U}

lemma factor (hf : fullFool F f) (A : X → X → Prop) :
    binaryRank (tensor F A) = card U * binaryRank A := by
  apply le_antisymm
  · obtain ⟨ι,fi,R,C,hc,ho,hu⟩ := rank_attained A
    refine rank_le ⟨U × ι,inferInstance,fun q x => q.1 = x.1 ∧ R q.2 x.2,
      fun q y => F q.1 y.1 ∧ C q.2 y.2,?_,?_,?_⟩
    · rw [card_prod]
      exact Nat.mul_le_mul_left _ hc
    · exact fun q x y hx hy => ⟨hx.1 ▸ hy.1,ho _ _ _ hx.2 hy.2⟩
    · intro x y h
      obtain ⟨i,⟨hi,hj⟩,he⟩ := hu _ _ h.2
      exact ⟨(x.1,i),⟨⟨rfl,hi⟩,h.1,hj⟩,fun q hq =>
        Prod.ext hq.1.1 (he _ ⟨hq.1.2,hq.2.2⟩)⟩
  · obtain ⟨ι,fi,R,C,hc,ho,hu⟩ := rank_attained (tensor F A)
    let I (i : U) := {q // (∃ x, R q (i,x)) ∧ ∃ y, C q (f i,y)}
    have lb (i : U) : binaryRank A ≤ card (I i) := by
      refine rank_le ⟨I i,inferInstance,fun q x => R q.val (i,x),
        fun q y => C q.val (f i,y),le_rfl,?_,?_⟩
      · exact fun q x y hx hy => (ho q.val _ _ hx hy).2
      · intro x y h
        obtain ⟨q,⟨hr,hc'⟩,he⟩ := hu (i,x) (f i,y) ⟨hf.1 i,h⟩
        exact ⟨⟨q,⟨x,hr⟩,⟨y,hc'⟩⟩,⟨hr,hc'⟩,fun _ h => Subtype.ext (he _ h)⟩
    let g (z : Σ i, I i) := z.2.val
    have inj : Function.Injective g := by
      rintro ⟨i,⟨q,⟨x,hx⟩,y,hy⟩⟩ ⟨j,⟨p,⟨a,ha⟩,b,hb⟩⟩ he
      change q = p at he
      subst p
      have e := hf.2 i j (ho q _ _ hx hb).1 (ho q _ _ ha hy).1
      subst j
      rfl
    calc
      _ = ∑ _i : U, binaryRank A := by simp
      _ ≤ ∑ i, card (I i) := Finset.sum_le_sum fun i _ => lb i
      _ = card (Σ i, I i) := card_sigma.symm
      _ ≤ card ι := card_le_of_injective g inj
      _ ≤ _ := hc

lemma factor_power (hf : fullFool F f) (A : X → X → Prop) (k : ℕ) :
    binaryRank (power (tensor F A) k) = card U ^ k * binaryRank (power A k) := by
  have hf' : fullFool (power F k) (fun x i => f (x i)) :=
    ⟨fun x i => hf.1 _,fun x y h g => funext fun i => hf.2 _ _ (h i) (g i)⟩
  have h := factor hf' (power A k)
  rw [card_fun,card_fin] at h
  rw [← h]
  let split (x : Fin k → U × X) := (fun i => (x i).1,fun i => (x i).2)
  let join (x : (Fin k → U) × (Fin k → X)) (i) := (x.1 i,x.2 i)
  apply le_antisymm
  · exact pull split split (fun _ _ => ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩)
  · exact pull join join (fun _ _ => ⟨fun h i => ⟨h.1 i,h.2 i⟩,
      fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩)

def onset (A : X → X → Prop) (m : ℕ) :=
  (∀ k < m, binaryRank (power A k) = binaryRank A ^ k) ∧
  (∀ k ≥ m, binaryRank (power A k) < binaryRank A ^ k)

theorem preserve [Nonempty U] (hf : fullFool F f) {A : X → X → Prop} {m : ℕ}
    (h : onset A m) : onset (tensor F A) m := by
  constructor
  · intro k hk
    rw [factor_power hf,factor hf,mul_pow,h.1 k hk]
  · intro k hk
    rw [factor_power hf,factor hf,mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (h.2 k hk) (Nat.pow_pos card_pos)

end Watson.Delay
