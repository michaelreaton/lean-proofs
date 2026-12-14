import Watson.WatsonHadamard
import Watson.WatsonClassification

/-!
# Optimality in the class of centered partitions

This is a restricted optimum. A center is a word on four letters. Its
rectangle must take all single erasures as rows, but its columns may be
an arbitrary subset of the incident columns. Different rectangles may
even use the same center. No parity rule is assumed in the lower bound.
-/
namespace Watson.Cover
open Fintype
open scoped Classical

def CenterCount (m n : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (R : Q → Row m 3 → Prop) (C : Q → Col m 3 → Prop)
    (v : Q → Word m 3), card Q = n ∧ Centers R C v ∧ Partition (layer m 3) Q R C

lemma construct {m : ℕ} (D : Set (Word m 3)) [Fintype D]
    (hd : ∀ e x y, x ∈ D → y ∈ D → incident x e → incident y e →
      (complete 3).parity e x = (complete 3).parity e y) :
    CenterCount m (4^(m+1) - card D) := by
  have aux (e : Col m 3) :
      ∃ b, ∀ x ∈ D, incident x e → (complete 3).parity e x = b := by
    by_cases h : ∃ y ∈ D, incident y e
    · obtain ⟨y,hy,he⟩ := h
      exact ⟨_,fun x hx hi => hd e x y hx hy hi he⟩
    · exact ⟨0,fun x hx hi => (h ⟨x,hx,hi⟩).elim⟩
  choose b hb using aux
  let Q := {x : Word m 3 // x ∉ D}
  let R (x : Q) (r : Row m 3) := extendsRow r x.val
  let C (x : Q) (e : Col m 3) :=
    incident x.val e ∧ (complete 3).parity e x.val ≠ b e
  refine ⟨Q,inferInstance,R,C,Subtype.val,?_,⟨fun _ _ => Iff.rfl,fun _ _ h => h.1⟩,
    fun _ _ _ hr he => legal hr he.1,?_⟩
  · unfold Q
    rw [card_subtype_compl (fun x => x ∈ D),card_fun,card_fin,card_fin]
  · intro r e h
    obtain ⟨x,⟨hr,he,hn⟩,hu⟩ := select r e h (b e)
    exact ⟨⟨x,fun hx => hn (hb e x hx he)⟩,⟨hr,he,hn⟩,
      fun w hw => Subtype.ext (hu w.val hw)⟩

/-- For every positive even exponent k, the least centered count
on the one-wildcard layer is 4^k - 2^k. -/
theorem optimal_even (l : ℕ) :
    IsLeast {n | CenterCount (l+1+l) n}
      (4^(l+1+(l+1)) - 2^(l+1+(l+1))) := by
  let D : Set (Word (l+1+l) 3) := Set.range (Edges.twice (m := l+1) (V := Fin 4))
  have hD : card D = 2^(l+1+(l+1)) := by
    let f : (Fin (l+1) → Fin 4) → D := fun x => ⟨Edges.twice x,x,rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        have he : Edges.twice x = Edges.twice y := congrArg Subtype.val h
        funext i
        simpa [Edges.twice] using congrFun he (Fin.castAdd (l+1) i)
      · rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩
    have he := ((bijective_iff_injective_and_card f).mp hf).2
    rw [card_fun,card_fin,card_fin] at he
    rw [← he,← two_mul, pow_mul]
    rfl
  constructor
  · have h := construct D (by
      rintro e _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy
      let e' : Fin ((l+1)+(l+1)) → Edge 3 := e
      have hu : (complete 3).meets (Edges.twice x) e' := fun i => hx i
      have hv : (complete 3).meets (Edges.twice y) e' := fun i => hy i
      exact (complete 3).same_parity e' x y hu hv)
    rw [hD] at h
    exact h
  · rintro n ⟨Q,fi,R,C,v,rfl,c,p⟩
    exact Nat.sub_le_iff_le_add.mpr (centered_lower c p)

theorem optimal_four : IsLeast {n | CenterCount 3 n} 240 :=
  optimal_even 1

#print axioms optimal_even
#print axioms optimal_four
#print axioms watson_drop
#print axioms classification
end Watson.Cover
