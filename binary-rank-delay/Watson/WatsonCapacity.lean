import Watson.WatsonCover

/-!
# A sharp covering lower bound for the one-wildcard layer

For a fixed slot the wildcard position is determined. In each other
position, either the first endpoint is fixed (at most d choices of the
other endpoint), or two distinct vertices have to occur in every edge
(at most two orders). This bounds the slot's capacity by d^m tests.
No disjointness of rectangles is required for this lower bound.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type}

lemma code {T : Type} (hd : 2 ≤ d) (a : T → Edge d)
    (h : ∀ u v, hits (a u).1 (a v)) :
    ∃ f : T → Fin d, ∀ u v, f u = f v → a u = a v := by
  by_cases hw : ∀ u v, (a u).1 = (a v).1
  · exact ⟨fun u => (a u).2, fun u v hh => Prod.ext (hw u v) hh⟩
  push Not at hw
  obtain ⟨x,y,hxy⟩ := hw
  let f (u : T) : Fin d :=
    if (a u).1 = (a x).1 then ⟨0,by omega⟩ else ⟨1,by omega⟩
  refine ⟨f, ?_⟩
  intro u v huv
  have he : (a u).1 = (a v).1 := by
    by_cases hu : (a u).1 = (a x).1 <;> by_cases hv : (a v).1 = (a x).1
    · exact hu.trans hv.symm
    · have := congrArg Fin.val huv
      simp [f,hu,hv] at this
    · have := congrArg Fin.val huv
      simp [f,hu,hv] at this
    · exact ((h u x).resolve_left hu).trans ((h v x).resolve_left hv).symm
  obtain ⟨z,hz⟩ : ∃ z, (a z).1 ≠ (a u).1 := by
    by_cases hx : (a x).1 = (a u).1
    · exact ⟨y,fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x,hx⟩
  have hs := ((h z u).resolve_left hz).symm.trans
    ((h z v).resolve_left (fun hy => hz (hy.trans he.symm)))
  rw [he] at hs
  exact Prod.ext he (Fin.succAbove_right_injective hs)

variable (R : Q → Row m d → Prop) (C : Q → Col m d → Prop)

lemma position {t u : Test m d} {s : Q × Fin (max d (m+1))}
    (ht : pays R C t s) (hu : pays R C u s) : t.1 = u.1 := by
  rcases ht.2 with h | h
  · exact (h (focus u) hu.1.1).symm
  rcases hu.2 with h' | h'
  · exact h' (focus t) ht.1.1
  · exact Fin.ext (h.symm.trans h')

theorem capacity (hd : 2 ≤ d) (ho : ∀ q r e, R q r → C q e → layer m d r e)
    (s : Q × Fin (max d (m+1))) : card {t // pays R C t s} ≤ d ^ m := by
  let T := {t // pays R C t s}
  have hh (j : Fin m) (t u : T) : hits (t.val.2 j).1 (u.val.2 j) := by
    obtain ⟨a,ha⟩ := u.property.1.2
    have h := ho s.1 (focus t.val) _ t.property.1.1 ha j
    change hits (t.val.2 j).1 (column u.val a (t.val.1.succAbove j)) at h
    rwa [position R C t.property u.property, other] at h
  choose f hf using fun j : Fin m => code hd (fun t : T => t.val.2 j) (hh j)
  let enc (t : T) (j : Fin m) := f j t
  have inj : Function.Injective enc := by
    intro t u h
    exact Subtype.ext (Prod.ext (position R C t.property u.property)
      (funext fun j => hf j t u (congrFun h j)))
  simpa only [card_fun, card_fin] using card_le_of_injective enc inj

lemma double_count {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) :
    (∑ a, card {b // P a b}) = ∑ b, card {a // P a b} := by
  let swap : (Σ a, {b // P a b}) ≃ (Σ b, {a // P a b}) :=
    { toFun := fun x => ⟨x.2.val, x.1, x.2.property⟩
      invFun := fun y => ⟨y.2.val, y.1, y.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [card_sigma] using card_congr swap

/-- The covering lower bound is sharp for every exponent. -/
theorem cover_lower [Fintype Q] (hd : 2 ≤ d)
    (ho : ∀ q r e, R q r → C q e → layer m d r e)
    (hu : ∀ r e, layer m d r e → ∃ q, R q r ∧ C q e) :
    min (m+1) d * (d+1)^m ≤ card Q := by
  have h : card (Test m d) * d ≤ card (Q × Fin (max d (m+1))) * d^m := by
    calc
      _ = ∑ _t : Test m d, d := by simp
      _ ≤ ∑ t, card {s // pays R C t s} :=
        Finset.sum_le_sum fun t _ => demand R C ho hu t
      _ = ∑ s, card {t // pays R C t s} := double_count (pays R C)
      _ ≤ ∑ _s : Q × Fin (max d (m+1)), d^m :=
        Finset.sum_le_sum fun s _ => capacity R C hd ho s
      _ = _ := by simp
  simp only [Test, Edge, card_prod, card_fun, card_fin, mul_pow] at h
  have hm : min (m+1) d * max d (m+1) = (m+1) * d := by
    rcases le_total (m+1) d with hk | hk
    · rw [min_eq_left hk, max_eq_left hk]
    · rw [min_eq_right hk, max_eq_right hk, mul_comm]
  have pos : 0 < max d (m+1) := by omega
  apply Nat.le_of_mul_le_mul_right (c := max d (m+1) * d^m) _
    (Nat.mul_pos pos (Nat.pow_pos (by omega)))
  calc
    _ = min (m+1) d * max d (m+1) * (d+1)^m * d^m := by ring
    _ = (m+1) * ((d+1)^m * d^m) * d := by rw [hm]; ring
    _ ≤ card Q * max d (m+1) * d^m := h
    _ = _ := by ring

#print axioms cover_lower
end Watson.Cover
