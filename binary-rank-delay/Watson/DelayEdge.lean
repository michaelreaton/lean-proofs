import Watson.WatsonLayer

/-!
# Avoiding other rows of a Kronecker power

Take all edges of a complete graph, in both orders. A row of the power
prescribes a vertex at some coordinates and is unrestricted elsewhere.
We can separate a row from a small family of rows that are not its
erasures. Two rows with the same wildcard positions have a common column
that simultaneously separates them from small families of strict extensions.
-/

namespace Watson.Delay
open Fintype Finset
open scoped Classical
variable {V : Type} {k : ℕ}

abbrev Edge (V : Type) := {p : V × V // p.1 ≠ p.2}
abbrev Row (V : Type) (k : ℕ) := Fin k → Option V
abbrev Col (V : Type) (k : ℕ) := Fin k → Edge V

def graph (V : Type) : Edges V (Edge V) where
  lo e := e.val.1
  hi e := e.val.2
  ne e := e.property

abbrev entry (r : Row V k) (c : Col V k) := power (graph V).inc k r c

def sub (s r : Row V k) : Prop := ∀ i, s i = none ∨ s i = r i

lemma antisymm {r s : Row V k} (a : sub r s) (b : sub s r) : r = s := by
  funext i
  specialize a i
  specialize b i
  grind

def shape (r : Row V k) (i : Fin k) := (r i).isSome

variable [Fintype V]

private lemma spare (S : Finset V) (h : S.card + 2 ≤ Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ x ∉ S ∧ y ∉ S := by
  have hc : 1 < Sᶜ.card := by rw [card_compl]; omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hc
  exact ⟨x,y,hne,mem_compl.mp hx,mem_compl.mp hy⟩

private lemma fresh (S : Finset (Row V k)) (h : S.card + 2 ≤ Fintype.card V)
    (i : Fin k) : ∃ e : Edge V, ∀ s ∈ S, (graph V).inc (s i) e → s i = none := by
  let T := (S.image (fun s => s i)).eraseNone
  have ht : T.card ≤ S.card := by
    exact le_trans (card_eraseNone_le _) card_image_le
  obtain ⟨x,y,hxy,hx,hy⟩ := spare T (by omega)
  refine ⟨⟨(x,y),hxy⟩,?_⟩
  intro s hs he
  rcases he with he | he | he
  · exact he
  · exact (hx (mem_eraseNone.mpr (mem_image.mpr ⟨s,hs,he⟩))).elim
  · exact (hy (mem_eraseNone.mpr (mem_image.mpr ⟨s,hs,he⟩))).elim

lemma solo (r : Row V k) (S : Finset (Row V k)) (h : S.card + 2 ≤ Fintype.card V) :
    ∃ c, entry r c ∧ ∀ s ∈ S, entry s c → sub s r := by
  have aux (i : Fin k) : ∃ e : Edge V, (graph V).inc (r i) e ∧
      ∀ s ∈ S, (graph V).inc (s i) e → s i = none ∨ s i = r i := by
    obtain ⟨e,he⟩ := fresh S h i
    cases hr : r i with
    | none => exact ⟨e,Or.inl rfl,fun s hs ha => Or.inl (he s hs ha)⟩
    | some x =>
      obtain ⟨y,hy,hz⟩ : ∃ y : V, x ≠ y ∧ ∀ s ∈ S, s i ≠ some y := by
        by_cases hx : x = e.val.1
        · exact ⟨e.val.2,hx ▸ e.property,fun s hs ha =>
            by simpa [ha] using he s hs (Or.inr (Or.inr ha))⟩
        · exact ⟨e.val.1,hx,fun s hs ha =>
            by simpa [ha] using he s hs (Or.inr (Or.inl ha))⟩
      refine ⟨⟨(x,y),hy⟩,Or.inr (Or.inl rfl),?_⟩
      intro s hs ha
      exact ha.elim Or.inl (fun hb => hb.elim Or.inr (fun hc => (hz s hs hc).elim))
  choose c hc using aux
  exact ⟨c,fun i => (hc i).1,fun s hs ha i => (hc i).2 s hs (ha i)⟩

lemma dual (r s : Row V k) (eq : shape r = shape s)
    (S : Finset (Row V k)) (h : S.card + 2 ≤ Fintype.card V) :
    ∃ c, entry r c ∧ entry s c ∧ ∀ a ∈ S, entry a c →
      (sub r a → a = r) ∧ (sub s a → a = s) := by
  have aux (i : Fin k) : ∃ e : Edge V, (graph V).inc (r i) e ∧ (graph V).inc (s i) e ∧
      ∀ a ∈ S, (graph V).inc (a i) e → r i = none → a i = none := by
    obtain ⟨e,he⟩ := fresh S h i
    have ee : (r i).isSome = (s i).isSome := congrFun eq i
    cases hr : r i <;> cases hs : s i <;> simp [hr,hs] at ee
    · exact ⟨e,Or.inl rfl,Or.inl rfl,fun a ha hb _ => he a ha hb⟩
    · rename_i x y
      by_cases hxy : x = y
      · subst y
        obtain ⟨z,hz⟩ : ∃ z, x ≠ z := by
          by_cases hx : x = e.val.1
          · exact ⟨e.val.2,hx ▸ e.property⟩
          · exact ⟨e.val.1,hx⟩
        exact ⟨⟨(x,z),hz⟩,Or.inr (Or.inl rfl),Or.inr (Or.inl rfl),by simp⟩
      · exact ⟨⟨(x,y),hxy⟩,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),by simp⟩
  choose c hc using aux
  refine ⟨c,fun i => (hc i).1,fun i => (hc i).2.1,?_⟩
  intro a ha he
  constructor
  · intro hra
    funext i
    rcases hra i with hn | hn
    · exact ((hc i).2.2 a ha (he i) hn).trans hn.symm
    · exact hn.symm
  · intro hsa
    funext i
    rcases hsa i with hn | hn
    · have ee : (r i).isSome = (s i).isSome := congrFun eq i
      have hr : r i = none := by simpa [hn] using ee
      exact ((hc i).2.2 a ha (he i) hr).trans hn.symm
    · exact hn.symm

end Watson.Delay
