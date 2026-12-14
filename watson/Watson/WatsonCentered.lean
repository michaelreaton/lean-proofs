import Watson.WatsonOddCode

/-!
# Centered partitions for all positive orders

The best possible saving from the four-letter word count is exactly
4^floor(k/2). This bounds a method, not the unrestricted binary rank.
The optimum 4^k - 4^floor(k/2) is below the layer's row count k 4^(k-1)
only from k = 4 on: at k = 2 and k = 3 it is 12 and 60, against 8 and 48.
-/
namespace Watson.Cover
open Fintype
open scoped Classical

private def pad {l : ℕ} (x : Fin l → Fin 4) : Word (l+l) 3 :=
  Fin.cons (α := fun _ => Fin 4) 0 (Edges.twice x)

private lemma pad_parity {l : ℕ} (e : Col (l+l) 3) (x y : Fin l → Fin 4)
    (hx : incident (pad x) e) (hy : incident (pad y) e) :
    (complete 3).parity e (pad x) = (complete 3).parity e (pad y) := by
  let e' (i : Fin (l+l)) := e i.succ
  have off (w : Fin l → Fin 4) (hw : incident (pad w) e) :
      (complete 3).meets (Edges.twice w) e' := by
    intro i
    have ht := hw i.succ
    simp only [pad,Fin.cons_succ] at ht
    exact ht
  have h := (complete 3).same_parity e' x y (off x hx) (off y hy)
  unfold Edges.parity
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [pad,Fin.cons_succ,Fin.cons_zero]
  exact congrArg (fun z => (complete 3).bit (e 0) 0 + z) h

theorem optimal_odd (l : ℕ) :
    IsLeast {n | CenterCount (l+l) n} (4^(l+l+1) - 2^(l+l)) := by
  let D : Set (Word (l+l) 3) := Set.range (pad (l := l))
  have hD : card D = 2^(l+l) := by
    let f : (Fin l → Fin 4) → D := fun x => ⟨pad x,x,rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        have he : pad x = pad y := congrArg Subtype.val h
        funext i
        simpa only [pad,Fin.cons_succ,Edges.twice,Fin.append_left] using
          congrFun he (Fin.castAdd l i).succ
      · rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩
    have he := ((bijective_iff_injective_and_card f).mp hf).2
    rw [card_fun,card_fin,card_fin] at he
    rw [← he,← two_mul,pow_mul]
    rfl
  constructor
  · have h := construct D (by
      rintro e _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy
      exact pad_parity e x y hx hy)
    rw [hD] at h
    exact h
  · rintro n ⟨Q,fi,R,C,v,rfl,c,p⟩
    let S := Finset.univ.filter (fun x => x ∉ Set.range v)
    have h := odd_bound l S (fun _ hx _ hy =>
      missing_even c p (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have hs : card {x // x ∉ Set.range v} ≤ 2^(l+l) := by
      rw [card_subtype]
      exact h
    rw [card_subtype_compl (fun x => x ∈ Set.range v),card_fun,card_fin,card_fin] at hs
    change 4^(l+l+1) - card (Set.range v) ≤ 2^(l+l) at hs
    have hr := card_range_le v
    omega

theorem centered_optimum (m : ℕ) :
    IsLeast {n | CenterCount m n} (4^(m+1) - 4^((m+1)/2)) := by
  obtain ⟨l,h⟩ : ∃ l, m = l+l ∨ m = l+1+l := ⟨m/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show (l+l+1)/2 = l by omega,show (4:ℕ)^l = 2^(l+l) by
        rw [← two_mul,pow_mul]; rfl]
    exact optimal_odd l
  · rw [show (l+1+l+1)/2 = l+1 by omega,show (4:ℕ)^(l+1) = 2^(l+1+(l+1)) by
        rw [← two_mul,pow_mul]; rfl]
    exact optimal_even l

#print axioms centered_optimum
#print axioms optimal_four
#print axioms watson_four
#print axioms watson_drop
#print axioms Edges.drop
#print axioms classification
#print axioms recovery_bound
end Watson.Cover
