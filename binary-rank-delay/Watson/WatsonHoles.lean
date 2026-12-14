import Watson.WatsonCenters

/-!
# Missing centers

In a centered partition, every column induces alternating membership
on the edges of its binary cube. No line can be missing two centers.
If the covering bound is met, every line must be missing one center.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type}
  {R : Q → Row m d → Prop} {C : Q → Col m d → Prop} {v : Q → Word m d}

def line (x y : Word m d) (i : Fin (m+1)) : Prop :=
  ∀ j, j ≠ i → x j = y j

def selected (C : Q → Col m d → Prop) (v : Q → Word m d)
    (e : Col m d) (x : Word m d) : Prop := ∃ q, C q e ∧ v q = x

lemma same_column (hd : 1 ≤ d) (x y : Word m d) :
    ∃ e, incident x e ∧ incident y e := by
  have aux (i : Fin (m+1)) : ∃ a : Edge d, hits (x i) a ∧ hits (y i) a := by
    by_cases h : y i = x i
    · exact ⟨(x i,⟨0,hd⟩),Or.inl rfl,Or.inl h⟩
    · obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq h
      exact ⟨(x i,b),Or.inl rfl,Or.inr hb.symm⟩
  choose e he using aux
  exact ⟨e,fun i => (he i).1,fun i => (he i).2⟩

lemma pair_only {a : Edge d} {x y z : Fin (d+1)}
    (hx : hits x a) (hy : hits y a) (hz : hits z a) (h : x ≠ y) : z = x ∨ z = y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;> grind

namespace Centers
variable (c : Centers R C v) (p : Partition (layer m d) Q R C)
include c p

lemma flip {x y : Word m d} {i : Fin (m+1)}
    (hxy : line x y i) (hne : x i ≠ y i) {e : Col m d}
    (hx : incident x e) (hy : incident y e) :
    selected C v e x ↔ ¬selected C v e y := by
  let r : Row m d := (i, fun j => x (i.succAbove j))
  have ax : extendsRow r x := fun _ => rfl
  have ay : extendsRow r y := fun j => (hxy _ (i.succAbove_ne j)).symm
  have hu := p.2 r e (legal ax hx)
  constructor
  · rintro ⟨q,hq,rfl⟩ ⟨w,hw,rfl⟩
    have heq := hu.unique (show R q r ∧ C q e from ⟨(c.rows q r).mpr ax,hq⟩)
      (show R w r ∧ C w e from ⟨(c.rows w r).mpr ay,hw⟩)
    exact hne (congrArg (fun a => v a i) heq)
  · intro hn
    obtain ⟨q,⟨hr,hq⟩,_⟩ := hu
    have hv := (c.rows q r).mp hr
    have hoff (z : Word m d) (hz : extendsRow r z) (he : v q i = z i) : v q = z := by
      funext j
      by_cases hj : j = i
      · exact hj.symm ▸ he
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      exact (hv l).trans (hz l).symm
    rcases pair_only (hx i) (hy i) (c.cols q e hq i) hne with he | he
    · exact ⟨q,hq,hoff x ax he⟩
    · exact (hn ⟨q,hq,hoff y ay he⟩).elim

lemma missing_unique (hd : 1 ≤ d) {x y : Word m d}
    (hx : x ∉ Set.range v) (hy : y ∉ Set.range v)
    {i : Fin (m+1)} (hl : line x y i) : x = y := by
  obtain ⟨e,he,hf⟩ := same_column hd x y
  have hi : x i = y i := by
    by_contra hn
    obtain ⟨q,_,hq⟩ := (c.flip p hl hn he hf).mpr
      (fun ⟨w,_,hw⟩ => hy ⟨w,hw⟩)
    exact hx ⟨q,hq⟩
  funext j
  exact if hj : j = i then hj.symm ▸ hi else hl j hj

lemma missing_exists [Fintype Q] (hd : 1 ≤ d) (hc : card Q ≤ d * (d+1)^m)
    (x : Word m d) (i : Fin (m+1)) :
    ∃ y, y ∉ Set.range v ∧ line x y i := by
  let H := {z : Word m d // z ∉ Set.range v}
  let erase (z : Word m d) (j : Fin m) := z (i.succAbove j)
  let f (z : H) := erase z.val
  have inj : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    apply c.missing_unique p hd z.property w.property (i := i)
    intro j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h l
  have hcard : card (Fin m → Fin (d+1)) ≤ card H := by
    change _ ≤ card {z : Word m d // z ∉ Set.range v}
    rw [card_subtype_compl (fun z => z ∈ Set.range v),card_fun,card_fun,card_fin,card_fin,card_fin]
    have hr := (card_range_le v).trans hc
    have hpow : (d+1)^(m+1) = d * (d+1)^m + (d+1)^m := by rw [pow_succ]; ring
    exact Nat.le_sub_of_add_le (by rw [hpow,add_comm]; exact Nat.add_le_add_right hr _)
  have sur : Function.Surjective f :=
    ((bijective_iff_injective_and_card f).mpr ⟨inj,le_antisymm (card_le_of_injective f inj) hcard⟩).2
  obtain ⟨z,hz⟩ := sur (erase x)
  refine ⟨z.val,z.property,?_⟩
  intro j hj
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  exact (congrFun hz l).symm

end Centers
end Watson.Cover
