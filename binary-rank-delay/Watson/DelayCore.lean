import Watson.DelaySymmetric
import Watson.DelayFactor

/-!
# Removing duplicate rows and columns

For symmetric matrices we can quotient by equality of rows. This
preserves the binary rank at every exponent. Our symmetric examples
also have a common neighbor for every pair of vertices.
-/
namespace Watson.Delay
open Fintype
open scoped Classical
variable {X : Type} (A : X → X → Prop)

def commonNeighbor := ∀ x y, ∃ z, A x z ∧ A y z
def symmetric := ∀ x y, A x y ↔ A y x

abbrev Core := Set.range A
noncomputable def rep (x : Core A) : X := x.property.choose
def proj (x : X) : Core A := ⟨A x,x,rfl⟩
def reduced (x y : Core A) := A (rep A x) (rep A y)

lemma row (x : Core A) : A (rep A x) = x.val := x.property.choose_spec

lemma project (hs : symmetric A) (x y : X) : reduced A (proj A x) (proj A y) ↔ A x y := by
  unfold reduced
  rw [row A]
  change A x (rep A (proj A y)) ↔ _
  rw [hs x, row A]
  exact hs y x

lemma reduced_inj (hs : symmetric A) : Function.Injective (reduced A) := by
  intro x y h
  apply Subtype.ext
  funext z
  have he (a : Core A) : reduced A a (proj A z) ↔ a.val z := by
    unfold reduced
    rw [hs, row A]
    change A z (rep A a) ↔ _
    rw [hs z,row A]
  exact propext ((he x).symm.trans ((congrFun h (proj A z)).to_iff.trans (he y)))

lemma reduced_mutual (hs : symmetric A) (h : commonNeighbor A) : commonNeighbor (reduced A) := by
  intro x y
  obtain ⟨z,hx,hy⟩ := h (rep A x) (rep A y)
  have aux (a : Core A) (ha : A (rep A a) z) : reduced A a (proj A z) := by
    unfold reduced
    rw [hs,row A]
    exact (hs _ _).mp ha
  exact ⟨_,aux x hx,aux y hy⟩

lemma reduced_rank [Fintype X] [Fintype (Core A)] (hs : symmetric A) (k : ℕ) :
    binaryRank (power (reduced A) k) = binaryRank (power A k) := by
  apply le_antisymm
  · exact pull (fun x => rep A ∘ x) (fun x => rep A ∘ x) (fun _ _ => Iff.rfl)
  · exact pull (fun x => proj A ∘ x) (fun x => proj A ∘ x)
      (fun _ _ => forall_congr' fun _ => (project A hs _ _).symm)

lemma reduce [Fintype X] [Fintype (Core A)] (hs : symmetric A) {m : ℕ} (h : onset A m) :
    onset (reduced A) m := by
  have he := reduced_rank A hs 1
  rw [one,one] at he
  constructor
  · intro k hk
    rw [reduced_rank A hs,he,h.1 k hk]
  · intro k hk
    rw [reduced_rank A hs,he]
    exact h.2 k hk

namespace Mixed
variable {V : Type}

private lemma common_edge (e : Edge V) (u v : Option V) :
    ∃ c, (graph V).inc u c ∧ (graph V).inc v c := by
  have other (a : V) : ∃ b, a ≠ b := by
    by_cases h : a = e.val.1
    · exact ⟨_,h ▸ e.property⟩
    · exact ⟨_,h⟩
  cases u <;> cases v
  · exact ⟨e,.inl rfl,.inl rfl⟩
  · rename_i a
    exact ⟨⟨(a,_),(other a).choose_spec⟩,.inl rfl,.inr (.inl rfl)⟩
  · rename_i a
    exact ⟨⟨(a,_),(other a).choose_spec⟩,.inr (.inl rfl),.inl rfl⟩
  · rename_i a b
    by_cases h : a = b
    · subst b
      exact ⟨⟨(a,_),(other a).choose_spec⟩,.inr (.inl rfl),.inr (.inl rfl)⟩
    · exact ⟨⟨(a,b),h⟩,.inr (.inl rfl),.inr (.inr rfl)⟩

lemma mutual_square (V : Type) (k : ℕ) : commonNeighbor (power (square V) k) := by
  intro x y
  choose c hc using fun i => common_edge (x i).2 (x i).1 (y i).1
  exact ⟨fun i => (none,c i),fun i => ⟨(hc i).1,.inl rfl⟩,fun i => ⟨(hc i).2,.inl rfl⟩⟩

theorem core_spectrum (m : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (A : X → X → Prop),
      symmetric A ∧ commonNeighbor A ∧ Function.Injective A ∧ onset A m := by
  let n := 2*length (m*m)
  let V := Fin n
  have hn : 1 < n := by unfold n length; omega
  obtain ⟨b,_,_,_,he,hl⟩ := symmetric_spectrum V m hm (card_fin _).ge
  let A := power (square V) b
  have hs : symmetric A := square_symm b
  let : Fintype (Core A) := (Set.finite_range A).fintype
  let e : Edge V := ⟨(⟨0,by omega⟩,⟨1,hn⟩),by intro h; have := congrArg Fin.val h; contradiction⟩
  exact ⟨Core A,inferInstance,⟨proj A (fun _ => (none,e))⟩,reduced A,fun _ _ => hs _ _,
    reduced_mutual A hs (mutual_square V b),reduced_inj A hs,reduce A hs ⟨he,hl⟩⟩

#print axioms core_spectrum
end Mixed
end Watson.Delay
