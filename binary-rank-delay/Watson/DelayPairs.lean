import Watson.DelayGraph

/-!
# A comparator with the same dimensions and the same number of ones

Take all unordered pairs as columns. Retain the all-ones row. On
the other rows replace ab by the empty set and ac by abcd. Thus two
ones move and every pair of rows still has a common column. A triangle
b → c → d → b with every remaining vertex pointing at d now supplies
a fooling set together with the empty column.
-/
namespace Watson.Delay.Pair
open Fintype
open scoped Classical
variable {V : Type}

abbrev K (V : Type) := {s : Finset V // s.card = 2}

noncomputable def edge (x y : V) (h : x ≠ y) : K V := ⟨{x,y},by simp [h]⟩

structure Four (V : Type) where
  a : V
  b : V
  c : V
  d : V
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable (p : Four V)

noncomputable def blank := edge p.a p.b p.ab
noncomputable def wide := edge p.a p.c p.ac
noncomputable def quad : Finset V := {p.a,p.b,p.c,p.d}

lemma bw : blank p ≠ wide p := by
  intro he
  have h : p.b ∈ (wide p).val := he ▸ (show p.b ∈ (blank p).val by simp [blank,edge])
  simp [wide,edge,p.ab.symm,p.bc] at h

lemma size : (quad p).card = 4 := by
  simp [quad,p.ab,p.ac,p.ad,p.bc,p.bd,p.cd]

noncomputable def change (e : K V) : Finset V :=
  if e = blank p then ∅ else if e = wide p then quad p else e.val

@[simp] lemma empty : change p (blank p) = ∅ := by simp [change]
@[simp] lemma four : change p (wide p) = quad p := by simp [change,(bw p).symm]

lemma injective : Function.Injective (change p) := by
  intro e f he
  have a := e.property
  have b := f.property
  have c := size p
  unfold change at he
  split_ifs at he <;> first | exact Subtype.ext he | grind [Finset.card_empty]

def inc (D : K V → Finset V) (r : Option V) (e : K V) := ∀ x, r = some x → x ∈ D e

noncomputable def dest (x : V) := if x = p.b then p.c else if x = p.d then p.b else p.d

lemma next_ne (x : V) : x ≠ dest p x := by
  have := p.bc
  have := p.bd
  unfold dest
  split_ifs <;> grind

lemma cycle (x : V) : x ≠ dest p (dest p x) := by
  have h := p.bc
  have g := p.bd
  have l := p.cd
  unfold dest
  split_ifs <;> grind

noncomputable def arrow (x : V) := edge x (dest p x) (next_ne p x)

lemma unchanged (x : V) : change p (arrow p x) = (arrow p x).val := by
  have disj : ∀ y, ∀ _hy : y = p.b ∨ y = p.c, arrow p x ≠ edge p.a y (by
      intro he
      rcases _hy with rfl|rfl; exact p.ab he; exact p.ac he) := by
    intro y hy he
    have h1 : p.a ∈ (arrow p x).val := he.symm ▸ (show p.a ∈
      (edge p.a y (by rcases hy with rfl|rfl; exact p.ab; exact p.ac)).val by simp [edge])
    have h2 : y ∈ (arrow p x).val := by rw [he]; simp [edge]
    simp only [arrow,edge,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    have ha := p.ab
    have hb := p.ac
    have hc := p.ad
    have hd := p.bd
    have hf := p.cd
    unfold dest at h1 h2
    split_ifs at h1 h2 <;> grind
  simp [change,blank,wide,disj _ (Or.inl rfl),disj _ (Or.inr rfl)]

noncomputable def mark : Option V → K V
  | none => blank p
  | some x => arrow p x

lemma hits (r) : inc (change p) r (mark p r) := by
  cases r with
  | none => simp [inc]
  | some x => simp only [inc,mark,unchanged]; simp [arrow,edge]

lemma fool (r s) (a : inc (change p) r (mark p s)) (b : inc (change p) s (mark p r)) :
    r = s := by
  cases r with
  | none => cases s <;> simp_all [inc,mark]
  | some x =>
    cases s with
    | none => simp [inc,mark] at a
    | some y =>
      have h := a x rfl
      have g := b y rfl
      simp only [mark,unchanged] at h g
      simp only [arrow,edge,Finset.mem_insert,Finset.mem_singleton] at h g
      have := cycle p x
      grind

lemma pairwise (r s : Option V) :
    ∃ e, inc (change p) r e ∧ inc (change p) s e := by
  cases r with
  | none => exact ⟨_,by simp [inc],hits p s⟩
  | some x =>
    cases s with
    | none => exact ⟨_,hits p _,by simp [inc]⟩
    | some y =>
      by_cases h : x = y
      · subst y
        exact ⟨_,hits p _,hits p _⟩
      let e := edge x y h
      have sub : ∃ f, e.val ⊆ change p f := by
        by_cases hb : e = blank p
        · refine ⟨wide p,?_⟩
          rw [hb,four]
          simp [blank,edge,quad]
        by_cases hw : e = wide p
        · refine ⟨wide p,?_⟩
          rw [hw,four]
          simp [wide,edge,quad]
        exact ⟨e,by simp [change,hb,hw]⟩
      obtain ⟨f,hf⟩ := sub
      exact ⟨f,by simpa [inc] using hf (show x ∈ e.val by simp [e,edge]),
        by simpa [inc] using hf (show y ∈ e.val by simp [e,edge])⟩

end Watson.Delay.Pair
