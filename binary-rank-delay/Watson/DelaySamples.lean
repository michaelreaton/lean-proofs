import Watson.DelayEdge

/-!
# Testing blocks in a product with a transpose

A strong sample is a list of columns through a row r such that only
erasures of r can see two different list positions. We also need a
weaker sample shared by any two rows of the same shape. Its condition
tests extensions of r only.
-/
namespace Watson.Delay.Mixed
open Fintype
open scoped Classical
variable {V : Type} {k L : ℕ}

def sample (r : Row V k) (T : Fin L → Col V k) : Prop :=
  (∀ i, entry r (T i)) ∧ ∀ a, sub r a → ∀ i j,
    entry a (T i) → entry a (T j) → i ≠ j → a = r

def strong (r : Row V k) (T : Fin L → Col V k) : Prop :=
  (∀ i, entry r (T i)) ∧ ∀ a i j, entry a (T i) → entry a (T j) → i ≠ j → sub a r

lemma strong.sample {r : Row V k} {T : Fin L → Col V k} (h : strong r T) :
    sample r T :=
  ⟨h.1,fun a ha i j hi hj hn => antisymm (h.2 a i j hi hj hn) ha⟩

variable [Fintype V]

private lemma matching (hn : 2*L ≤ card V) :
    ∃ f : Fin L → Edge V, ∀ i j x,
      (graph V).inc x (f i) → (graph V).inc x (f j) → i ≠ j → x = none := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Bool × Fin L) ≤ card V by simpa using hn)
  let f (i : Fin L) : Edge V := ⟨(p (false,i),p (true,i)),
    fun h => by simpa using p.injective h⟩
  have hit (x) (i) (h : (graph V).inc x (f i)) (hx : x ≠ none) :
      ∃ b, x = some (p (b,i)) := by
    rcases h.resolve_left hx with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  refine ⟨f,?_⟩
  intro i j x hi hj hn'
  by_contra hx
  obtain ⟨a,ha⟩ := hit x i hi hx
  obtain ⟨b,hb⟩ := hit x j hj hx
  exact hn' (congrArg Prod.snd (p.injective (Option.some.inj (ha.symm.trans hb))))

lemma tests (hn : 2*L ≤ card V) (r : Row V k) :
    ∃ T : Fin L → Col V k, strong r T := by
  obtain ⟨f,h⟩ := matching hn
  have localTest (l : Fin k) : ∃ g : Fin L → Edge V,
      (∀ i, (graph V).inc (r l) (g i)) ∧ ∀ x i j,
      (graph V).inc x (g i) → (graph V).inc x (g j) → i ≠ j → x = none ∨ x = r l := by
    cases hr : r l with
    | none => exact ⟨f,fun _ => Or.inl rfl,fun x i j hi hj hn' => Or.inl (h i j x hi hj hn')⟩
    | some a =>
      have sel (i : Fin L) : ∃ b, a ≠ b ∧ (graph V).inc (some b) (f i) := by
        by_cases ha : a = (f i).val.1
        · exact ⟨_,ha ▸ (f i).property,Or.inr (Or.inr rfl)⟩
        · exact ⟨_,ha,Or.inr (Or.inl rfl)⟩
      choose b hb using sel
      refine ⟨fun i => ⟨(a,b i),(hb i).1⟩,fun _ => Or.inr (Or.inl rfl),?_⟩
      intro x i j hi hj hij
      by_cases hx : x = none ∨ x = some a
      · exact hx
      have aux (t) (ht : (graph V).inc x ⟨(a,b t),(hb t).1⟩) : (graph V).inc x (f t) := by
        rcases ht with ht|ht|ht
        · exact (hx (Or.inl ht)).elim
        · exact (hx (Or.inr ht)).elim
        · exact ht.symm ▸ (hb t).2
      exact Or.inl (h i j x (aux i hi) (aux j hj) hij)
  choose g hg using localTest
  exact ⟨fun i l => g l i,fun i l => (hg l).1 i,
    fun a i j hi hj hij l => (hg l).2 (a l) i j (hi l) (hj l) hij⟩

lemma shared (hn : 2*L ≤ card V) {r s : Row V k} (eq : shape r = shape s) :
    ∃ T : Fin L → Col V k, sample r T ∧ sample s T := by
  obtain ⟨f,h⟩ := matching hn
  have aux (l : Fin k) : ∃ g : Fin L → Edge V,
      (∀ i, (graph V).inc (r l) (g i) ∧ (graph V).inc (s l) (g i)) ∧
      ∀ x i j, (graph V).inc x (g i) → (graph V).inc x (g j) → i ≠ j →
        (r l = none ∨ s l = none) → x = none := by
    have he : (r l).isSome = (s l).isSome := congrFun eq l
    cases hr : r l <;> cases hs : s l <;> simp [hr,hs] at he
    · exact ⟨f,fun _ => ⟨Or.inl rfl,Or.inl rfl⟩,fun x i j hi hj hij _ => h i j x hi hj hij⟩
    · rename_i x y
      have pair (i : Fin L) : ∃ e : Edge V, (graph V).inc (some x) e ∧
          (graph V).inc (some y) e := by
        by_cases hx : x = y
        · subst y
          obtain ⟨z,hz⟩ : ∃ z, x ≠ z := by
            by_cases hx : x = (f i).val.1
            · exact ⟨_,hx ▸ (f i).property⟩
            · exact ⟨_,hx⟩
          exact ⟨⟨(x,z),hz⟩,Or.inr (Or.inl rfl),Or.inr (Or.inl rfl)⟩
        · exact ⟨⟨(x,y),hx⟩,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
      choose g hg using pair
      exact ⟨g,hg,by simp⟩
  choose g hg using aux
  refine ⟨fun i l => g l i,⟨fun i l => ((hg l).1 i).1,?_⟩,fun i l => ((hg l).1 i).2,?_⟩
  · intro a ha i j hi hj hij
    funext l
    rcases ha l with hl|hl
    · exact ((hg l).2 _ i j (hi l) (hj l) hij (.inl hl)).trans hl.symm
    · exact hl.symm
  · intro a ha i j hi hj hij
    funext l
    rcases ha l with hl|hl
    · exact ((hg l).2 _ i j (hi l) (hj l) hij (.inr hl)).trans hl.symm
    · exact hl.symm

end Watson.Delay.Mixed
