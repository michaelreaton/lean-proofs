import Pentagulation.PentagulationSixCoverAudit

/-!
# Deleting the marked face leaves the other vertices connected

We use the equivalent formulation that a locally constant function
on the remaining vertices is constant. The unmarked corners in each
pentagon form one arc, and the rim graph connects the incident arcs.
-/
namespace Pentagulation.Six.Graph
open SphereMap
open scoped Classical
open Finset

variable {n p v : ℕ} {M : SphereMap n p v} {α : Type}

private def arcOK (s : Fin 5 → Bool) : Prop :=
  (∀ i, s i → ∀ j, s j → i ≠ j → finRotate 5 i = j ∨ finRotate 5 j = i) →
    ∃ a : Fin 5, let b := finRotate 5 a; let c := finRotate 5 b
                 let d := finRotate 5 c; let e := finRotate 5 d
                 s b = false ∧ s c = false ∧ s d = false ∧
                   ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e

private theorem arcTable : ∀ a b c d e : Bool, arcOK ![a,b,c,d,e] := by
  unfold arcOK
  decide +kernel

private theorem arc : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → finRotate 5 i = j ∨ finRotate 5 j = i) →
    ∃ a b c d e : Fin 5, finRotate 5 a = b ∧ finRotate 5 b = c ∧
      finRotate 5 c = d ∧ finRotate 5 d = e ∧
      b ∉ s ∧ c ∉ s ∧ d ∉ s ∧ ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
  intro s small
  let t (i : Fin 5) := decide (i ∈ s)
  have h : arcOK t := by
    have he : t = ![t 0,t 1,t 2,t 3,t 4] := by funext i; fin_cases i <;> rfl
    exact he.symm ▸ arcTable _ _ _ _ _
  obtain ⟨a,ha⟩ := h (by simpa [t] using small)
  refine ⟨a,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  simpa [t] using ha

theorem across (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (g : Fin v → α) (local_eq : ∀ u w, M.graph.Adj u w →
      ¬M.OnMarked u → ¬M.OnMarked w → g u = g w) (f : Fin p) :
    ∃ z, ∀ d, dartFace d = some f → ¬M.OnMarked (M.tail d) → g (M.tail d) = z := by
  let u (i : Fin 5) := M.tail (.inr (f,i))
  let s := M.rimCorners f
  have edge (i j) (he : finRotate 5 i = j) (hi : i ∉ s) (hj : j ∉ s) :
      g (u i) = g (u j) := by
    subst j
    apply local_eq
    · exact ⟨.inr (f,i),rfl,(M.facial_step _).symm⟩
    · exact fun h => hi (M.mem_rimCorners.mpr h)
    · exact fun h => hj (M.mem_rimCorners.mpr h)
  have small (i) (hi : i ∈ s) (j) (hj : j ∈ s) (h : i ≠ j) :
      finRotate 5 i = j ∨ finRotate 5 j = i := by
    obtain ⟨a,ha⟩ := M.mem_rimCorners.mp hi
    obtain ⟨b,hb⟩ := M.mem_rimCorners.mp hj
    simpa only [faceNext_inr,Sum.inr.injEq,Prod.mk.injEq,true_and] using
      (M.boundary_contact hc (by omega) h ha hb).1
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,hb,hc',hd,all⟩ := arc s small
  have h₁ := edge b c bc hb hc'
  have h₂ := edge c d cd hc' hd
  refine ⟨g (u c),?_⟩
  rintro (i|⟨f',i⟩) he hi
  · contradiction
  have hf : f' = f := Option.some.inj he
  subst f'
  have h : i ∉ s := fun h => hi (M.mem_rimCorners.mp h)
  change g (u i) = _
  rcases all i with rfl | rfl | rfl | rfl | rfl
  · exact (edge _ _ ab h hb).trans h₁
  · exact h₁
  · rfl
  · exact h₂.symm
  · exact (h₂.trans (edge _ _ de hd h)).symm

theorem unmarked_constant (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (g : Fin v → α) (local_eq : ∀ u w, M.graph.Adj u w →
      ¬M.OnMarked u → ¬M.OnMarked w → g u = g w) :
    ∃ c, ∀ u, ¬M.OnMarked u → g u = c := by
  choose color hcolor using across hc hn g local_eq
  have cross (d : Dart n p) {f : Fin p} (hf : dartFace d = some f)
      (hu : ¬M.OnMarked (M.tail (M.reverse d))) : g (M.tail (M.reverse d)) = color f := by
    rw [← M.facial_step] at hu ⊢
    exact hcolor _ _ ((dartFace_faceNext _).trans hf) hu
  have rim_eq (f j) (h : (M.rimGraph hn).Adj f j) : color f = color j := by
    obtain ⟨d,hf,hj,-⟩ := h
    by_cases h : M.OnMarked (M.tail d)
    · have hu : ¬M.OnMarked (M.tail (M.reverse d)) := by
        intro e
        have := M.dartFace_eq_none_of_marked_endpoints hc (by omega) h e
        simp [hf,hj] at this
      exact (cross d hf hu).symm.trans (hcolor _ _ hj hu)
    · have hh : ¬ M.OnMarked (M.tail (M.reverse (M.reverse d))) := by rwa [M.reverse_involutive]
      have he := cross _ hj hh
      rw [M.reverse_involutive] at he
      exact (hcolor _ _ hf h).symm.trans he
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < M.rimPentagons.card by
    rw [M.card_rimPentagons hc hn]; omega)
  have shared (j) (hj : j ∈ M.rimPentagons) : color j = color f := by
    obtain ⟨w⟩ := M.rimGraph_reachable hn hj hf
    clear hj hf
    induction w with
    | nil => rfl
    | cons h _ ih => exact (rim_eq _ _ h).trans ih
  have touch (d : Dart n p) (h : M.OnMarked (M.tail d))
      (hh : ¬ M.OnMarked (M.tail (M.reverse d))) :
      g (M.tail (M.reverse d)) = color f := by
    rcases d with i | ⟨j,i⟩
    · exact (hh ⟨finRotate n i,(M.facial_step _).symm⟩).elim
    · exact (cross _ (show dartFace (n := n) (.inr (j,i)) = some j from rfl) hh).trans
        (shared j (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨i,M.mem_rimCorners.mpr h⟩⟩))
  let z (u) := if M.OnMarked u then color f else g u
  have step (d) : z (M.tail (M.reverse d)) = z (M.tail d) := by
    unfold z
    split_ifs with h a b
    · rfl
    · have := touch (M.reverse d) h (by rwa [M.reverse_involutive])
      rwa [M.reverse_involutive,eq_comm] at this
    · exact touch d b h
    · exact (local_eq _ _ ⟨d,rfl,rfl⟩ b h).symm
  let a : Fin n := ⟨0,by omega⟩
  refine ⟨color f,fun u hu => ?_⟩
  have := M.const_of_dart (M.graph_connected hc) z step u (M.tail (.inl a))
  simpa [z,hu,show M.OnMarked (M.tail (.inl a)) from ⟨a,rfl⟩] using this

end Pentagulation.Six.Graph
