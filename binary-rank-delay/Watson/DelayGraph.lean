import Watson.DelayCore
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Prescribed first failure for adjacency matrices

The graph may be required to have distinct neighborhoods and a common
neighbor for every pair of vertices, or to be bipartite with distinct
neighborhoods and with a walk of length at most three between any pair.
The rank is that of the entire symmetric adjacency matrix. Rectangles
are oriented, with no condition pairing them with their transposes.
-/
namespace Watson.Delay
open Fintype
open scoped Classical
variable {U X : Type} {F : U → U → Prop} {A : X → X → Prop}

lemma inj_tensor (hf : Function.Injective F) (ha : Function.Injective A)
    (h1 : ∀ i, ∃ j, F i j) (h2 : ∀ x, ∃ y, A x y) : Function.Injective (tensor F A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have eq (l z) : (F i l ∧ A x z) ↔ (F j l ∧ A y z) := (congrFun h (l,z)).to_iff
  obtain ⟨a,hi⟩ := h1 i
  obtain ⟨b,hj⟩ := h1 j
  obtain ⟨c,hx⟩ := h2 x
  obtain ⟨d,hy⟩ := h2 y
  apply Prod.ext
  · exact hf (funext fun l => propext ⟨fun hl => ((eq l c).mp ⟨hl,hx⟩).1,
      fun hl => ((eq l d).mpr ⟨hl,hy⟩).1⟩)
  · exact ha (funext fun z => propext ⟨fun hz => ((eq a z).mp ⟨hi,hz⟩).2,
      fun hz => ((eq b z).mpr ⟨hj,hz⟩).2⟩)

lemma common_tensor (hf : commonNeighbor F) (ha : commonNeighbor A) :
    commonNeighbor (tensor F A) := by
  intro x y
  obtain ⟨l,h,g⟩ := hf x.1 y.1
  obtain ⟨z,p,q⟩ := ha x.2 y.2
  exact ⟨(l,z),⟨h,p⟩,g,q⟩

lemma common_power (ha : commonNeighbor A) (k : ℕ) : commonNeighbor (power A k) := by
  intro x y
  choose z hz using fun i => ha (x i) (y i)
  exact ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩

lemma hasNeighbor (ha : commonNeighbor A) (x : X) : ∃ y, A x y :=
  ⟨_,(ha x x).choose_spec.1⟩

def colored (U : Type) (hs : symmetric A) : SimpleGraph (U × X) where
  Adj := tensor (fun i j : U => i ≠ j) A
  symm := ⟨fun _ _ h => ⟨h.1.symm,(hs _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma color_inj (U : Type) : Function.Injective (fun i j : U => i ≠ j) := by
  intro i j h
  by_contra hn
  exact ((congrFun h j).to_iff.mp hn) rfl

lemma triangle : fullFool (fun i j : Fin 3 => i ≠ j) (fun i => i+1) := by
  unfold fullFool
  decide +kernel

lemma common_three : commonNeighbor (fun i j : Fin 3 => i ≠ j) := by
  intro i j
  by_cases h : i ≠ 0 ∧ j ≠ 0
  · exact ⟨0,h⟩
  by_cases g : i ≠ 1 ∧ j ≠ 1
  · exact ⟨1,g⟩
  exact ⟨2,by grind⟩

theorem graph_spectrum (m : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G : SimpleGraph X),
      Function.Injective G.Adj ∧ (∀ x y, ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ k < m, binaryRank (power G.Adj k) = binaryRank G.Adj ^ k) ∧
      (∀ k ≥ m, binaryRank (power G.Adj k) < binaryRank G.Adj ^ k) := by
  obtain ⟨X,fx,nx,A,hs,hc,hi,h⟩ := Mixed.core_spectrum m hm
  exact ⟨Fin 3 × X,inferInstance,inferInstance,colored (Fin 3) hs,
    inj_tensor (color_inj _) hi (hasNeighbor common_three) (hasNeighbor hc),
    common_tensor common_three hc,preserve triangle h⟩

theorem bipartite_spectrum (m : ℕ) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G : SimpleGraph X) (color : X → Bool),
      Function.Injective G.Adj ∧ (∀ x y, G.Adj x y → color x ≠ color y) ∧
      (∀ x y, (∃ z, G.Adj x z ∧ G.Adj z y) ∨
        ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y) ∧
      (∀ k < m, binaryRank (power G.Adj k) = binaryRank G.Adj ^ k) ∧
      (∀ k ≥ m, binaryRank (power G.Adj k) < binaryRank G.Adj ^ k) := by
  obtain ⟨X,fx,nx,A,hs,hc,hi,h⟩ := Mixed.core_spectrum m hm
  have hf : fullFool (fun i j : Bool => i ≠ j) (!·) := by unfold fullFool; decide +kernel
  refine ⟨Bool × X,inferInstance,inferInstance,colored Bool hs,Prod.fst,
    inj_tensor (color_inj _) hi (fun i => ⟨_,hf.1 i⟩) (hasNeighbor hc),
    fun _ _ e => e.1,?_,preserve hf h⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    obtain ⟨z,hx,hy⟩ := hc x y
    exact .inl ⟨(!i,z),⟨hf.1 i,hx⟩,(hf.1 i).symm,(hs _ _).mp hy⟩
  · obtain ⟨u,hu⟩ := hasNeighbor hc x
    obtain ⟨v,hv,hy⟩ := hc u y
    exact .inr ⟨(j,u),(i,v),⟨e,hu⟩,⟨Ne.symm e,hv⟩,e,(hs _ _).mp hy⟩

#print axioms graph_spectrum
#print axioms bipartite_spectrum
end Watson.Delay
