import Watson.WatsonShift

/-!
# Paired words

For a power of order 2m we discard the n^m words consisting of a repeated
block. Two such words meeting the same column differ in paired positions,
so their parity is the same even when the edges in those positions differ.
-/
namespace Watson.Edges
open Fintype
open scoped Classical
variable {V C : Type} {m : ℕ} (G : Edges V C) [DecidableEq V]

private lemma bit_pair (c d : C) (x y : V)
    (a : x = G.lo c ∨ x = G.hi c) (b : y = G.lo c ∨ y = G.hi c)
    (u : x = G.lo d ∨ x = G.hi d) (v : y = G.lo d ∨ y = G.hi d) :
    G.bit c x + G.bit d x = G.bit c y + G.bit d y := by
  by_cases h : x = y
  · rw [h]
  have aux (e : C) (hx : x = G.lo e ∨ x = G.hi e) (hy : y = G.lo e ∨ y = G.hi e) :
      G.bit e x + G.bit e y = 1 := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (h (hx.trans hy.symm)).elim
    · simp [hx, hy, bit, (G.ne e).symm]
    · simp [hx, hy, bit, (G.ne e).symm]
    · exact (h (hx.trans hy.symm)).elim
  have calc2 : ∀ p q r s : ZMod 2, p + q = 1 → r + s = 1 → p + r = q + s := by
    decide +kernel
  exact calc2 _ _ _ _ (aux c a b) (aux d u v)

def twice (x : Fin m → V) : Fin (m+m) → V := Fin.append x x

lemma same_parity (e : Fin (m+m) → C) (x y : Fin m → V)
    (hx : G.meets (twice x) e) (hy : G.meets (twice y) e) :
    G.parity e (twice x) = G.parity e (twice y) := by
  unfold parity
  rw [Fin.sum_univ_add, Fin.sum_univ_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h0 := hx (Fin.castAdd m i)
  have h1 := hy (Fin.castAdd m i)
  have h2 := hx (Fin.natAdd m i)
  have h3 := hy (Fin.natAdd m i)
  simp only [twice, Fin.append_left, Fin.append_right] at h0 h1 h2 h3 ⊢
  exact G.bit_pair _ _ _ _ h0 h1 h2 h3

/-- A bound for the augmented incidence matrix of *any* loopless
multigraph. At order equal to the (even) vertex count the one-wildcard
layer costs strictly less than the number of its rows. -/
theorem paired_bound [Fintype V] [Nonempty V] (m : ℕ) :
    HasBound (power G.inc (m+m))
      (((card V + 1)^(m+m) - (m+m) * card V ^ (m+m-1)) +
       (card V ^ (m+m) - card V ^ m)) := by
  let D : Set (Fin (m+m) → V) := Set.range (twice (m := m) (V := V))
  have hd : card V ^ m ≤ card D := by
    let f : (Fin m → V) → D := fun x => ⟨twice x, x, rfl⟩
    have hf : Function.Injective f := by
      intro x y h
      have he : twice x = twice y := congrArg Subtype.val h
      funext i
      simpa [twice] using congrFun he (Fin.castAdd m i)
    simpa only [card_fun, card_fin] using card_le_of_injective f hf
  have hs : (m+m) * card V ^ (m+m-1) ≤
      card {r : Fin (m+m) → Option V // single r} := by
    generalize he : m+m = k
    cases k with
    | zero => simp
    | succ l => exact count_layer l
  have h := G.shifted D (by
    rintro e _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy
    exact G.same_parity e x y hx hy)
  obtain ⟨ι,fi,r,c,hc,hp⟩ := h
  exact ⟨ι,fi,r,c,hc.trans (Nat.add_le_add (Nat.sub_le_sub_left hs _) (Nat.sub_le_sub_left hd _)),hp⟩

#print axioms paired_bound
end Watson.Edges
