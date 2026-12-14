import Watson.WatsonTight

/-!
# The geometry forced by an optimal cover

Above the threshold every rectangle in a minimum cover is centered at
one word. Its row set is exactly the k single erasures of that word.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type}

structure Centers (R : Q → Row m d → Prop) (C : Q → Col m d → Prop)
    (v : Q → Word m d) : Prop where
  rows : ∀ q r, R q r ↔ extendsRow r (v q)
  cols : ∀ q e, C q e → incident (v q) e

private lemma two_orders (S : Set (Edge d)) [Fintype S] {x y : Fin (d+1)} (hne : x ≠ y)
    (h : ∀ a ∈ S, hits x a ∧ hits y a) : card S ≤ 2 := by
  let f : S → Bool := fun a => decide (x = a.val.1)
  have hf : Function.Injective f := by
    intro a b he
    obtain ⟨ha,ha'⟩ := h a.val a.property
    obtain ⟨hb,hb'⟩ := h b.val b.property
    have eq : x = a.val.1 ↔ x = b.val.1 := by simpa [f] using he
    apply Subtype.ext
    by_cases hax : x = a.val.1
    · have hbx := eq.mp hax
      have hp := hax.symm.trans hbx
      have hs := (ha'.resolve_left (fun h => hne (hax.trans h.symm))).symm.trans
        (hb'.resolve_left (fun h => hne (hbx.trans h.symm)))
      rw [hp] at hs
      exact Prod.ext hp (Fin.succAbove_right_injective hs)
    · have hbx := mt eq.mpr hax
      have say := ha.resolve_left hax
      have sby := hb.resolve_left hbx
      have hya := ha'.resolve_right (fun h => hne (say.trans h.symm))
      have hyb := hb'.resolve_right (fun h => hne (sby.trans h.symm))
      have hp := hya.symm.trans hyb
      have hs := say.symm.trans sby
      rw [hp] at hs
      exact Prod.ext hp (Fin.succAbove_right_injective hs)
  simpa using card_le_of_injective f hf

namespace Tight
variable [Fintype Q] {R : Q → Row m d → Prop} {C : Q → Col m d → Prop}
    (h : Tight R C)
include h

lemma unique_vertex (q : Q) (i : Fin (m+1)) :
    ∃! x, ∀ e, C q e → hits x (e i) := by
  have hk := h.hk
  have hd := h.hd
  have : Nontrivial (Fin (m+1)) := one_lt_card_iff_nontrivial.mp (by rw [card_fin]; omega)
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨r,hr,hrl⟩ := h.represented q l
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show i ≠ l from hl.symm)
  have hx : ∀ e, C q e → hits (r.2 j) (e i) := by
    intro e he
    have hu := h.ones q r e hr he j
    rwa [hrl,hj] at hu
  refine ⟨r.2 j,hx,?_⟩
  intro y hy
  by_contra hn
  let S := Set.range (fun t : {t // pays R C t (slot d q l)} => t.val.2 j)
  have hc : card S ≤ 2 := by
    apply two_orders S hn
    rintro _ ⟨t,rfl⟩
    obtain ⟨a,ha⟩ := t.property.1.2
    have he : column t.val a i = t.val.2 j := by
      have hjt : t.val.1.succAbove j = i := by rw [h.fixed t.property, hj]
      rw [← hjt,other]
    change hits y (t.val.2 j) ∧ hits (r.2 j) (t.val.2 j)
    rw [← he]
    exact ⟨hy _ ha,hx _ ha⟩
  exact (by omega : ¬ d ≤ 2) ((h.projections q l j).trans hc)

theorem centers : ∃ v, Centers R C v := by
  choose v hv using fun q i => (h.unique_vertex q i).exists
  have all (q : Q) (r : Row m d) (hr : R q r) : extendsRow r (v q) := by
    intro j
    exact (h.unique_vertex q _).unique (hv q _) (fun e he => h.ones q r e hr he j)
  refine ⟨v,?_,?_⟩
  · intro q r
    refine ⟨all q r,fun he => ?_⟩
    obtain ⟨u,hu,hi⟩ := h.represented q r.1
    have heq : u = r := by
      refine Prod.ext hi ?_
      funext j
      have hu' := all q u hu j
      rw [hi] at hu'
      exact hu'.symm.trans (he j)
    exact heq ▸ hu
  · exact fun q e he i => hv q i e he

end Tight
#print axioms Tight.centers
end Watson.Cover
