import Watson.WatsonCapacity

/-!
# Exact covering numbers and the first strict partition saving

For the one-wildcard layer of the augmented complete graph incidence
matrix the Boolean rank is min(k,n−1) n^(k−1), where n ≥ 3 and k ≥ 1.
Its binary rank is strictly below the row count exactly when k ≥ n.
The covering construction uses a modular checksum. The disjoint
construction uses a shifted parity instead.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ}

abbrev Word (m d : ℕ) := Fin (m+1) → Fin (d+1)

def extendsRow (r : Row m d) (v : Word m d) : Prop :=
  ∀ j, v (r.1.succAbove j) = r.2 j

def incident (v : Word m d) (e : Col m d) : Prop := ∀ i, hits (v i) (e i)

def fill (r : Row m d) (x : Fin (d+1)) : Word m d :=
  Fin.insertNth (α := fun _ => Fin (d+1)) r.1 x r.2

@[simp] lemma fill_at (r : Row m d) (x : Fin (d+1)) : fill r x r.1 = x := by
  simp [fill]

@[simp] lemma fill_off (r : Row m d) (x : Fin (d+1)) (j : Fin m) :
    fill r x (r.1.succAbove j) = r.2 j := by simp [fill]

lemma common (r : Row m d) (x y : Fin (d+1)) (i : Fin (m+1)) (hi : i ≠ r.1) :
    fill r x i = fill r y i := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  simp

lemma fill_good {r : Row m d} {e : Col m d} (h : layer m d r e)
    {x : Fin (d+1)} (hx : hits x (e r.1)) :
    extendsRow r (fill r x) ∧ incident (fill r x) e := by
  refine ⟨fun j => fill_off r x j, (Fin.forall_iff_succAbove r.1).mpr ⟨?_,?_⟩⟩
  · simpa only [fill_at] using hx
  · intro j
    rw [fill_off]
    exact h j

lemma legal {r : Row m d} {e : Col m d} {v : Word m d}
    (hr : extendsRow r v) (he : incident v e) : layer m d r e := by
  intro j
  rw [← hr j]
  exact he _

def HasCover {A B : Type} (M : A → B → Prop) (n : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (R : Q → A → Prop) (C : Q → B → Prop),
    card Q ≤ n ∧ (∀ q r e, R q r → C q e → M r e) ∧
      ∀ r e, M r e → ∃ q, R q r ∧ C q e

private lemma sum_card :
    card {v : Word m d // ∑ i, v i ≠ 0} ≤ d * (d+1)^m := by
  let f : {v : Word m d // ∑ i, v i ≠ 0} →
      {x : Fin (d+1) // x ≠ 0} × (Fin m → Fin (d+1)) :=
    fun v => (⟨∑ i, v.val i, v.property⟩, fun i => v.val i.succ)
  have hf : Function.Injective f := by
    intro u v h
    have hs : ∑ i, u.val i = ∑ i, v.val i := congrArg (fun p => p.1.val) h
    have ht : (fun i : Fin m => u.val i.succ) = (fun i : Fin m => v.val i.succ) :=
      congrArg Prod.snd h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ht] at hs
    apply Subtype.ext
    funext i
    exact Fin.cases (add_right_cancel hs) (fun j => congrFun ht j) i
  have hc := card_le_of_injective f hf
  rw [card_prod, card_subtype_compl (fun x => x = 0), card_subtype_eq,
    card_fun, card_fin, card_fin] at hc
  exact hc

private lemma sum_changes (r : Row m d) {x y : Fin (d+1)} (h : x ≠ y) :
    (∑ i, fill r x i) ≠ ∑ i, fill r y i := by
  rw [← Finset.sum_erase_add _ (fill r x) (Finset.mem_univ r.1),
      ← Finset.sum_erase_add _ (fill r y) (Finset.mem_univ r.1), fill_at, fill_at]
  have hu : (∑ i ∈ Finset.univ.erase r.1, fill r x i) =
      ∑ i ∈ Finset.univ.erase r.1, fill r y i :=
    Finset.sum_congr rfl fun i hi => common r x y i (Finset.mem_erase.mp hi).1
  rw [hu]
  exact fun he => h (add_left_cancel he)

theorem cover_upper (m d : ℕ) : HasCover (layer m d) (min (m+1) d * (d+1)^m) := by
  rcases le_total (m+1) d with h | h
  · rw [min_eq_left h]
    refine ⟨Row m d,inferInstance,fun q r => q = r,layer m d,?_,?_,?_⟩
    · simp [Row]
    · rintro q r e rfl he
      exact he
    · exact fun r e he => ⟨r,rfl,he⟩
  · rw [min_eq_right h]
    refine ⟨{v : Word m d // ∑ i, v i ≠ 0},inferInstance,
      fun v r => extendsRow r v.val,fun v e => incident v.val e,sum_card,
      fun _ _ _ hr he => legal hr he,?_⟩
    intro r e he
    let a := e r.1
    by_cases hz : ∑ i, fill r a.1 i = 0
    · have hn := sum_changes r (a.1.succAbove_ne a.2)
      rw [hz] at hn
      exact ⟨⟨_,hn⟩,fill_good he (Or.inr rfl)⟩
    · exact ⟨⟨_,hz⟩,fill_good he (Or.inl rfl)⟩

theorem exact_cover (m d : ℕ) (hd : 2 ≤ d) :
    IsLeast {n | HasCover (layer m d) n} (min (m+1) d * (d+1)^m) := by
  refine ⟨cover_upper m d, ?_⟩
  rintro n ⟨Q,fi,R,C,hc,ho,hu⟩
  exact (cover_lower R C hd ho hu).trans hc

#print axioms exact_cover
end Watson.Cover
