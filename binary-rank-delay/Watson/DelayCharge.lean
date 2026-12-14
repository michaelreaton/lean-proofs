import Watson.DelayOwners
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Counting incidences with high-degree rows

An incidence with a clean owner's rectangle costs one slot per shape per
high row. Every other incidence is charged to an unassigned rectangle X.
Record two rows, the high row u and a row r of X extending u.
For a direct incidence with X set r = u. Otherwise r is a low row
whose assigned rectangle is the one being counted. There are just five
possibilities per coordinate for this record, even when X mixes layers.
-/

namespace Watson.Delay
open Fintype
open scoped Classical
variable {V Q : Type} {k t : ℕ}

private def symbol (e : Edge V) (i : Fin 5) : Option V × Option V :=
  match i with
  | 0 => (none, none)
  | 1 => (none, some e.val.1)
  | 2 => (some e.val.1, some e.val.1)
  | 3 => (none, some e.val.2)
  | 4 => (some e.val.2, some e.val.2)

private lemma record {u r : Row V k} {c : Col V k} (a : sub u r) (b : entry r c) :
    ∃ w : Fin k → Fin 5, ∀ i, symbol (c i) (w i) = (u i, r i) := by
  have aux (i : Fin k) : ∃ j, symbol (c i) j = (u i, r i) := by
    rcases b i with h | h | h
    · have hu : u i = none := (a i).elim id fun hu => hu.trans h
      exact ⟨0,by rw [hu,h]; rfl⟩
    · rcases a i with ha | ha
      · exact ⟨1,by rw [ha,h]; rfl⟩
      · exact ⟨2,by rw [ha,h]; rfl⟩
    · rcases a i with ha | ha
      · exact ⟨3,by rw [ha,h]; rfl⟩
      · exact ⟨4,by rw [ha,h]; rfl⟩
  exact Classical.axiomOfChoice aux

variable [Fintype Q] {R : Q → Row V k → Prop} {C : Q → Col V k → Prop}
namespace Owners
variable (P : Owners R C t)

abbrev High (R : Q → Row V k → Prop) (C : Q → Col V k → Prop) (t : ℕ) :=
  {r // ¬low R C t r}

abbrev Extra := {q // ¬P.assigned q}

abbrev Slot := (High R C t × (Fin k → Bool)) ⊕ (P.Extra × (Fin k → Fin 5))

-- Use a fixed column of X to make the decoding independent of the incidence.
private noncomputable def base (q : Q) (h : ∃ c, C q c) : Col V k := h.choose

def charge (u : High R C t) (q : Q) : P.Slot → Prop
  | .inl (v,w) => u = v ∧ ∃ r, P.clean r ∧ P.pick r = q ∧ shape r = w
  | .inr (x,w) => ∃ (r : Row V k) (h : ∃ c, C x.val c),
      (∀ i, symbol (base x.val h i) (w i) = (u.val i,r i)) ∧
      (if r = u.val then x.val else P.pick r) = q

private lemma extra_charge (hp : Partition entry Q R C)
    {u : High R C t} {q x : Q} {r : Row V k}
    (hx : ¬P.assigned x) (hm : meets R C r x) (hs : sub u.val r)
    (he : (if r = u.val then x else P.pick r) = q) :
    ∃ j, P.charge u q j := by
  obtain ⟨w,hw⟩ := record hs (hp.1 x r _ hm.1 hm.2.choose_spec)
  exact ⟨.inr (⟨x,hx⟩,w),r,hm.2,hw,he⟩

lemma allocate (hp : Partition entry Q R C) (u : High R C t) (q : Q)
    (hm : meets R C u.val q) : ∃ j, P.charge u q j := by
  by_cases h : P.assigned q
  · obtain ⟨r,hr,rfl⟩ := h
    by_cases hc : P.clean r
    · exact ⟨.inl (u,shape r),rfl,r,hc,rfl,rfl⟩
    have hx : ∃ x, meets R C r x ∧ ¬P.assigned x := by
      by_contra! hn
      exact hc ⟨hr,hn⟩
    obtain ⟨x,h1,h2⟩ := hx
    have hne : r ≠ u.val := fun e => u.property (e ▸ hr)
    exact P.extra_charge hp h2 h1 (P.erased r hr _ hm.1) (ite_eq_right hne)
  · exact P.extra_charge hp h hm (fun _ => Or.inr rfl) (ite_eq_left rfl)

lemma unique [Fintype V] (hp : Partition entry Q R C) (hn : 2*t + 2 ≤ card V)
    {u v : High R C t} {q p : Q} {j : P.Slot}
    (hu : meets R C u.val q) (hv : meets R C v.val p)
    (a : P.charge u q j) (b : P.charge v p j) : u = v ∧ q = p := by
  rcases j with ⟨z,w⟩ | ⟨x,w⟩
  · obtain ⟨rfl,r,hr,rfl,er⟩ := a
    obtain ⟨rfl,s,hs,rfl,es⟩ := b
    exact ⟨rfl,congrArg P.pick (P.distinct hp hn hr hs hu.1 hv.1 (er.trans es.symm))⟩
  · obtain ⟨r,h,hr,eq⟩ := a
    obtain ⟨s,g,hs,ep⟩ := b
    have he (i) : (u.val i,r i) = (v.val i,s i) := (hr i).symm.trans (hs i)
    have eu : u = v := Subtype.ext (funext fun i => congrArg Prod.fst (he i))
    have er : r = s := funext fun i => congrArg Prod.snd (he i)
    subst v s
    exact ⟨rfl,eq.symm.trans ep⟩

theorem counting [Fintype V] (hp : Partition entry Q R C) (hn : 2*t + 2 ≤ card V) :
    card (High R C t) * t ≤ card (High R C t) * 2^k + card P.Extra * 5^k := by
  let I := Σ u : High R C t, ↥(near R C u.val)
  have hm (a : I) : meets R C a.1.val a.2.val := (near_iff R C).mp a.2.property
  choose f hf using fun a : I => P.allocate hp a.1 a.2.val (hm a)
  have inj : Function.Injective f := by
    rintro ⟨u,q⟩ ⟨v,p⟩ h
    obtain ⟨rfl,e⟩ := P.unique hp hn (hm ⟨u,q⟩) (hm ⟨v,p⟩) (h ▸ hf ⟨u,q⟩) (hf ⟨v,p⟩)
    exact congrArg (Sigma.mk u) (Subtype.ext e)
  calc
    _ = ∑ _u : High R C t, t := by simp
    _ ≤ ∑ u : High R C t, card ↥(near R C u.val) := by
      apply Finset.sum_le_sum
      intro u _
      rw [Fintype.card_coe]
      exact le_of_not_gt u.property
    _ = card I := (card_sigma).symm
    _ ≤ card P.Slot := card_le_of_injective f inj
    _ = _ := by simp [Slot]

end Owners
end Watson.Delay
