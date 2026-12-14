import Watson.WatsonCentered
import Watson.WatsonFaces

/-!
# An obstruction to compressing the full cube

A cover that never mixes rows having different numbers of wildcards
needs at least 125 rectangles. This holds even if overlaps are allowed.
Thus the method giving the strict saving at power four is sharp in its
first exponent, among partitions treating the layers separately.
-/
namespace Watson.Cube
open Fintype
open scoped Classical

abbrev Rows := Fin 3 → Fin 5
def stars (r : Rows) : ℕ := ∑ i, if r i = 4 then 1 else 0

private def point (x : Fin 3 → Fin 4) : Rows := fun i => (x i).castSucc
private def witness : Fin 4 → Fin 6 := ![0,3,1,2]

private theorem fool :
    (∀ x : Fin 4, table x.castSucc (witness x) = true) ∧
    ∀ x y : Fin 4, table x.castSucc (witness y) = true →
      table y.castSucc (witness x) = true → x = y := by decide +kernel

private def edge (a : Cover.Edge 3) : Fin 6 :=
  (![![0,1,2],![0,3,4],![1,3,5],![2,4,5]] : Fin 4 → Fin 3 → Fin 6) a.1 a.2

private lemma check_edge (x : Fin 4) (a : Cover.Edge 3) :
    watson x.castSucc (edge a) ↔ Cover.hits x a := by
  unfold watson Cover.hits
  revert x a
  decide +kernel

private def erase (r : Cover.Row 2 3) : Rows :=
  Fin.insertNth (α := fun _ => Fin 5) r.1 4 (fun j => (r.2 j).castSucc)

private lemma star (a : Fin 6) : watson 4 a := by
  unfold watson
  revert a
  decide +kernel

private lemma vertex_ne (x : Fin 4) : x.castSucc ≠ 4 := by revert x; decide +kernel

private lemma one (r : Cover.Row 2 3) : stars (erase r) = 1 := by
  unfold stars
  rw [Fin.sum_univ_succAbove _ r.1]
  simp [erase,vertex_ne]

private lemma erased (r : Cover.Row 2 3) (e : Cover.Col 2 3) :
    power watson 3 (erase r) (edge ∘ e) ↔ Cover.layer 2 3 r e := by
  unfold power
  rw [Fin.forall_iff_succAbove r.1]
  simp only [erase,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Function.comp_apply,
    star,true_and,check_edge]
  rfl

private def keep (r : Face) : Rows := fun i => if i = r.1 then r.2.castSucc else 4

private lemma two (r : Face) : stars (keep r) = 2 := by
  unfold stars
  rw [Fin.sum_univ_succAbove _ r.1]
  simp [keep,Fin.succAbove_ne,vertex_ne]

private lemma kept (r : Face) (e : Column) :
    power watson 3 (keep r) e ↔ face r e := by
  constructor
  · intro h
    simpa [keep,face] using h r.1
  · intro h i
    by_cases hi : i = r.1
    · simpa [keep,hi] using (show watson r.2.castSucc (e r.1) from h)
    · simpa [keep,hi] using star (e i)

variable {Q : Type} [Fintype Q] (R : Q → Rows → Prop) (C : Q → Column → Prop)

def touches (s : Fin 4) (q : Q) : Prop := ∃ r, R q r ∧ stars r = s.val

theorem layer_sum
    (ho : ∀ q r e, R q r → C q e → power watson 3 r e)
    (hu : ∀ r e, power watson 3 r e → ∃ q, R q r ∧ C q e) :
    125 ≤ ∑ s : Fin 4, card {q // touches R s q} := by
  let A (s : Fin 4) := {q // touches R s q}
  have sub (s : Fin 4) (r : Rows) (e : Column)
      (h : power watson 3 r e) (hs : stars r = s.val) :
      ∃ q : A s, R q.val r ∧ C q.val e := by
    obtain ⟨q,hr,he⟩ := hu r e h
    exact ⟨⟨q,r,hr,hs⟩,hr,he⟩
  have z : 64 ≤ card (A 0) := by
    have aux (x : Fin 3 → Fin 4) : ∃ q : A 0,
        R q.val (point x) ∧ C q.val (witness ∘ x) :=
      sub 0 _ _ (fun i => fool.1 (x i)) (by simp [stars,point,vertex_ne])
    choose f hf using aux
    have inj : Function.Injective f := by
      intro x y h
      have hx := hf x
      rw [h] at hx
      funext i
      exact fool.2 (x i) (y i) (ho _ _ _ hx.1 (hf y).2 i) (ho _ _ _ (hf y).1 hx.2 i)
    simpa [card_fun] using card_le_of_injective f inj
  have o : 48 ≤ card (A 1) := by
    have h := Cover.cover_lower (m := 2) (d := 3)
      (fun (q : A 1) r => R q.val (erase r))
      (fun q e => C q.val (edge ∘ e)) (by decide)
      (fun q r e hr he => (erased r e).mp (ho _ _ _ hr he))
      (fun r e h => sub 1 _ _ ((erased r e).mpr h) (one r))
    exact h
  have t : 12 ≤ card (A 2) := face_lower
    (fun (q : A 2) r => R q.val (keep r)) (fun q => C q.val)
    (fun _ r e hr he => (kept r e).mp (ho _ _ _ hr he))
    (fun r e h => sub 2 _ _ ((kept r e).mpr h) (two r))
  have a : 1 ≤ card (A 3) := by
    obtain ⟨q,_⟩ := sub 3 (fun _ => 4) (fun _ => 0) (fun _ => star _) (by simp [stars])
    exact card_pos_iff.mpr ⟨q⟩
  rw [Fin.sum_univ_four]
  change 125 ≤ card (A 0) + card (A 1) + card (A 2) + card (A 3)
  omega

theorem must_mix
    (ho : ∀ q r e, R q r → C q e → power watson 3 r e)
    (hu : ∀ r e, power watson 3 r e → ∃ q, R q r ∧ C q e)
    (small : card Q < 125) :
    ∃ q r s, R q r ∧ R q s ∧ stars r ≠ stars s := by
  by_contra! h
  let f : (Σ i : Fin 4, {q // touches R i q}) → Q := fun x => x.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,⟨q,hq⟩⟩ ⟨j,⟨u,hu'⟩⟩ he
    change q = u at he
    subst u
    obtain ⟨r,hr,hi⟩ := hq
    obtain ⟨s,hs,hj⟩ := hu'
    have eq : i = j := Fin.ext (hi.symm.trans ((h q r s hr hs).trans hj))
    subst j
    rfl
  have hc := card_le_of_injective f inj
  rw [card_sigma] at hc
  exact (not_le_of_gt small) ((layer_sum R C ho hu).trans hc)

#print axioms must_mix
#print axioms layer_sum
end Watson.Cube
