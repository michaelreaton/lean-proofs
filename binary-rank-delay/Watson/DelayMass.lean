import Watson.DelayCompare

/-!
# The two lifts have equal support sizes

The support of a tensor product is a product of supports. The support
of a symmetric lift is two independent copies of the incidence support.
On a simple graph this count is twice the number of edges.
-/
namespace Watson.Delay.Pair
open Fintype
open scoped Classical

abbrev Supp {X Y : Type} (A : X → Y → Prop) := {p : X × Y // A p.1 p.2}

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma power_count (A : X → X → Prop) (k : ℕ) :
    card (Supp (power A k)) = card (Supp A)^k := by
  let e : Supp (power A k) ≃ (Fin k → Supp A) :=
    { toFun := fun x i => ⟨(x.val.1 i,x.val.2 i),x.property i⟩
      invFun := fun f => ⟨(fun i => (f i).val.1,fun i => (f i).val.2),fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using card_congr e

lemma tensor_count (F : Y → Y → Prop) (A : X → X → Prop) :
    card (Supp (tensor F A)) = card (Supp F) * card (Supp A) := by
  let e : Supp (tensor F A) ≃ Supp F × Supp A :=
    { toFun := fun x => (⟨(x.val.1.1,x.val.2.1),x.property.1⟩,
                          ⟨(x.val.1.2,x.val.2.2),x.property.2⟩)
      invFun := fun x => ⟨((x.1.val.1,x.2.val.1),(x.1.val.2,x.2.val.2)),
        x.1.property,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using card_congr e

variable {V : Type} [Fintype V]

lemma lift_count (D : K V → Finset V) : card (Supp (lift D)) = card (Supp (inc D)) ^ 2 := by
  let e : Supp (lift D) ≃ Supp (inc D) × Supp (inc D) :=
    { toFun := fun x => (⟨(x.val.1.1,x.val.2.2),x.property.1⟩,
                          ⟨(x.val.2.1,x.val.1.2),x.property.2⟩)
      invFun := fun x => ⟨((x.1.val.1,x.2.val.2),(x.2.val.1,x.1.val.2)),
        x.1.property,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [pow_two] using card_congr e

lemma column_count (D : K V → Finset V) (e : K V) :
    card {r // inc D r e} = (D e).card + 1 := by
  let f : {r // inc D r e} ≃ Option ↥(D e) :=
    { toFun := fun r => match hr : r.val with
        | none => none
        | some x => some ⟨x,r.property x hr⟩
      invFun := fun o => match o with
        | none => ⟨none,by simp [inc]⟩
        | some x => ⟨some x.val,by simp [inc]⟩
      left_inv := by rintro ⟨_|x,h⟩ <;> rfl
      right_inv := by rintro (_|x) <;> rfl }
  simpa using card_congr f

lemma inc_count (D : K V → Finset V) :
    card (Supp (inc D)) = ∑ e, ((D e).card + 1) := by
  let f : Supp (inc D) ≃ Σ e, {r // inc D r e} :=
    { toFun := fun x => ⟨x.val.2,x.val.1,x.property⟩
      invFun := fun x => ⟨(x.2.val,x.1),x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_congr f,card_sigma]
  exact Finset.sum_congr rfl fun e _ => column_count D e

theorem equinumerous (p : Four V) :
    card (Supp (lift (orig V))) = card (Supp (lift (change p))) := by
  have shift (e : K V) :
      (orig V e).card + 1 + (if e = wide p then 2 else 0) =
        (change p e).card + 1 + (if e = blank p then 2 else 0) := by
    have h : (orig V e).card = 2 := e.property
    rw [h]
    by_cases hb : e = blank p
    · subst e; simp [bw]
    by_cases hw : e = wide p
    · subst e; simp [(bw p).symm,size]
    simp [change,hb,hw,e.property]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => shift e)
  simp only [Finset.sum_add_distrib] at h
  rw [lift_count,lift_count,inc_count,inc_count]
  exact congrArg (fun n : ℕ => n^2) (by simpa [Finset.sum_add_distrib] using h)

end Watson.Delay.Pair
