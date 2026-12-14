import Watson.DelayGrid

/-!
# Bounding the exceptional rectangles

Choose one principal rectangle at every block that has one. Other
rectangles are extras. The shadow of a rectangle consists of all
erasures of all blocks it touches. Each shadow has size at most 9^k.
Every chosen rectangle failing the breadth test has its principal
block in an extra's shadow. Indeed, if no extra meets this block,
the grid bound gives a failure strictly higher in the erasure order.
-/
namespace Watson.Delay.Mixed
open Fintype
open scoped Classical
variable {V Q : Type} {k L : ℕ} (R C : Side V Q k)

def shadow (q : Q) (z : Block V k) := ∃ w, touch R C q w ∧ below z w

def hasMain (z : Block V k) := ∃ q, main R C q z

abbrev Principal := {z // hasMain R C z}
noncomputable def pick (z : Principal R C) : Q := z.property.choose

def extra (q : Q) := ¬∃ z, pick R C z = q

def small (L : ℕ) (q : Q) := ¬∃ z, broad R C L q z

def volume (k : ℕ) := 3^k * 3^k

variable {R C}

lemma chosen (z : Principal R C) : main R C (pick R C z) z.val := z.property.choose_spec

lemma distinct : Function.Injective (pick R C) := by
  intro z w h
  have hz := chosen z
  rw [h] at hz
  exact Subtype.ext (below_eq ((chosen w).2 _ hz.1) (hz.2 _ (chosen w).1))

private lemma erase_visible {r s : Row V k} {c} (a : sub r s) (b : entry s c) :
    entry r c := by
  intro i
  rcases a i with h|h
  · exact .inl h
  · rw [h]
    exact b i

lemma shadow_size [Fintype V] (hp : Partition cross Q R C) (q : Q) :
    card {z // shadow R C q z} ≤ volume k := by
  by_cases h : ∃ w, touch R C q w
  · obtain ⟨w,⟨e,he⟩,c,hc⟩ := h
    let Z := {z // shadow R C q z}
    have see (z : Z) : entry z.val.1 c ∧ entry z.val.2 e := by
      obtain ⟨y,hy,hz⟩ := z.property
      have h := visible hp he hc hy
      exact ⟨erase_visible hz.1 h.1,erase_visible hz.2 h.2⟩
    let f (z : Z) := (label c z.val.1,label e z.val.2)
    have hi : Function.Injective f := by
      intro z w h
      exact Subtype.ext (Prod.ext (decode (see z).1 (see w).1 (congrArg Prod.fst h))
        (decode (see z).2 (see w).2 (congrArg Prod.snd h)))
    simpa [volume] using card_le_of_injective f hi
  · have h0 : IsEmpty {z // shadow R C q z} :=
      ⟨fun z => h ⟨z.property.choose,z.property.choose_spec.1⟩⟩
    simp

variable [Fintype V]

private noncomputable def above (z : Block V k) := Finset.univ.filter (below z)

private lemma decrease {z w : Block V k} (h : below z w) (hne : w ≠ z) :
    (above w).card < (above z).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,transit h (Finset.mem_filter.mp hx).2⟩
  · intro g
    have hz : z ∈ above z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,refl z⟩
    exact hne (below_eq (Finset.mem_filter.mp (g hz)).2 h)

lemma obstruction (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    (hl : 4*cap k < L) (z : Principal R C) (hs : ¬broad R C L (pick R C z) z.val) :
    ∃ x, extra R C x ∧ shadow R C x z.val := by
  by_contra h
  apply hs
  apply large hp hn hl (chosen z)
  intro q hq
  by_cases he : extra R C q
  · exact (h ⟨q,he,z.val,hq,refl _⟩).elim
  obtain ⟨w,rfl⟩ := Classical.byContradiction (fun hn' => he hn')
  by_cases hw : w.val = z.val
  · exact .inl (congrArg _ (Subtype.ext hw))
  have hwz := (chosen w).2 _ hq
  refine .inr ⟨w.val,?_,hw⟩
  by_contra hsmall
  obtain ⟨x,hx,y,hy,hw'⟩ := obstruction hp hn hl w hsmall
  exact h ⟨x,hx,y,hy,transit hwz hw'⟩
termination_by (above z.val).card
decreasing_by exact decrease hwz hw

variable [Fintype Q]

lemma balance :
    card (Block V k) + card {q // extra R C q} =
    card Q + card {z // ¬hasMain R C z} := by
  let f : Principal R C → {q // ∃ z, pick R C z = q} := fun z => ⟨_,z,rfl⟩
  have he : card (Principal R C) = card {q // ∃ z, pick R C z = q} := by
    apply card_of_bijective (f := f)
    constructor
    · exact fun z w h => distinct (congrArg Subtype.val h)
    · rintro ⟨q,z,rfl⟩
      exact ⟨z,rfl⟩
  have h1 := card_subtype_le (hasMain R C)
  have h2 := card_subtype_le (fun q => ∃ z, pick R C z = q)
  unfold Principal at he
  unfold extra
  rw [card_subtype_compl,card_subtype_compl]
  rw [← he] at h2 ⊢
  exact (show ∀ a b c : ℕ, c ≤ a → c ≤ b → a + (b - c) = b + (a - c) from by intros; omega) _ _ _ h1 h2

lemma small_bound (hp : Partition cross Q R C) (hn : 2*L ≤ card V) (hl : 4*cap k < L) :
    card {q // small R C L q} ≤ card {q // extra R C q} * (1 + volume k) := by
  let X := {q // extra R C q}
  let I := X ⊕ (Σ x : X, {z // shadow R C x.val z})
  let S := {q // small R C L q}
  have aux (q : S) : ∃ i : I, match i with
    | .inl x => x.val = q.val
    | .inr a => ∃ z : Principal R C, z.val = a.2.val ∧ pick R C z = q.val := by
    by_cases h : ∃ z, pick R C z = q.val
    · obtain ⟨z,hz⟩ := h
      have hs : ¬broad R C L (pick R C z) z.val := fun h' => q.property ⟨z.val,hz ▸ h'⟩
      obtain ⟨x,hx,h⟩ := obstruction hp hn hl z hs
      exact ⟨.inr ⟨⟨x,hx⟩,z.val,h⟩,z,rfl,hz⟩
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
  choose f hf using aux
  have inj : Function.Injective f := by
    intro p q h
    have a := hf p
    have b := hf q
    rw [h] at a
    generalize f q = i at a b
    cases i with
    | inl x => exact Subtype.ext (a.symm.trans b)
    | inr y =>
      obtain ⟨z,hz,ep⟩ := a
      obtain ⟨w,hw,eq⟩ := b
      exact Subtype.ext (ep.symm.trans ((congrArg _ (Subtype.ext (hz.trans hw.symm))).trans eq))
  have hh : (∑ x : X, card {z // shadow R C x.val z}) ≤ card X * volume k := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x : X => fun _ => shadow_size hp x.val)
  apply (card_le_of_injective f inj).trans
  rw [card_sum,card_sigma,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left hh _

end Watson.Delay.Mixed
