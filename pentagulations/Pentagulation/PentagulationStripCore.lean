import Pentagulation.PentagulationStatement

/-!
# Ribbon maps with explicitly listed facial cycles

A map can be described using darts grouped by their tail vertices.
The facial lists then relabel its darts into the indices used by `SphereMap`.
-/

namespace Pentagulation.Strip

open Function

/-- The dart reversal and the cyclic order at each vertex. -/
structure Ribbon (V D : Type) where
  tail : D → V
  rev : D → D
  rotate : D → D
  rev_rev : Involutive rev
  loopless : ∀ d, tail d ≠ tail (rev d)
  edges : Injective fun d => (tail d, tail (rev d))
  tails : Surjective tail
  rotate_tail : ∀ d, tail (rotate d) = tail d
  orbit : ∀ d e, tail d = tail e → ∃ k : ℕ, (rotate^[k]) d = e

namespace Ribbon

variable {V D : Type}

/-- Advancing a dart around its face crosses the edge and turns at the head. -/
def step (R : Ribbon V D) (d : D) : D := R.rotate (R.rev d)

@[simp] theorem tail_step (R : Ribbon V D) (d : D) :
    R.tail (R.step d) = R.tail (R.rev d) := R.rotate_tail _

@[simp] theorem step_rev (R : Ribbon V D) (d : D) :
    R.step (R.rev d) = R.rotate d := by simp [step, R.rev_rev d]

/-- The simple graph underlying a ribbon map. -/
def graph (R : Ribbon V D) : SimpleGraph V where
  Adj u w := ∃ d, R.tail d = u ∧ R.tail (R.rev d) = w
  symm := ⟨fun _ _ ⟨d, hu, hw⟩ => ⟨R.rev d, hw, by rw [R.rev_rev d, hu]⟩⟩
  loopless := ⟨fun _ ⟨d, h, h'⟩ => R.loopless d (h.trans h'.symm)⟩

end Ribbon

/-- Three-connectivity on an arbitrary finite vertex type. -/
def Robust {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 < Fintype.card V ∧ ∀ removed : Finset V, removed.card ≤ 2 →
    (G.induce {x | x ∉ removed}).Connected

theorem robust_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : Robust G) : Robust H := by
  classical
  refine ⟨(Fintype.card_congr e.toEquiv).symm ▸ h.1, ?_⟩
  intro removed hcard
  let r := removed.map e.toEquiv.symm.toEmbedding
  have hr : r.card ≤ 2 := by simpa [r] using hcard
  have he (x : V) : x ∉ r ↔ e x ∉ removed := by simp [r]
  let e' : G.induce {x | x ∉ r} ≃g H.induce {x | x ∉ removed} :=
    { toEquiv :=
        { toFun := fun x => ⟨e x, (he x).mp x.property⟩
          invFun := fun x => ⟨e.symm x, (he (e.symm x)).mpr (by rw [e.apply_symm_apply]; exact x.property)⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x) }
      map_rel_iff' := e.map_rel_iff }
  exact e'.connected_iff.mp (h.2 r hr)

/-- A directed cycle given in its cyclic order, including the closing step. -/
def Follows {D : Type} (next : D → D) (l : List D) : Prop :=
  l.IsChain (fun a b => next a = b) ∧
    ∀ a b, l.getLast? = some a → l.head? = some b → next a = b

/-- A list of faces covers the darts exactly once. Each face has distinct tail vertices. -/
structure Faces {V D : Type} (R : Ribbon V D) (F : Type) where
  word : F → List D
  follows : ∀ f, Follows R.step (word f)
  simple : ∀ f, ((word f).map R.tail).Nodup
  cover : ∀ d, ∃! f, d ∈ word f

namespace Faces

variable {V D F : Type} {R : Ribbon V D} (B : Faces R F)

noncomputable def dartEquiv : (Σ f, Fin (B.word f).length) ≃ D :=
  Equiv.ofBijective (fun d => (B.word d.1).get d.2) (by
  classical
  constructor
  · rintro ⟨f, i⟩ ⟨g, j⟩ hij
    change (B.word f).get i = (B.word g).get j at hij
    have hf := (B.cover ((B.word f).get i)).unique
      (List.get_mem _ _) (hij.symm ▸ List.get_mem (B.word g) j)
    subst g
    have hnodup := List.Nodup.of_map R.tail (B.simple f)
    exact congrArg (Sigma.mk f) ((List.nodup_iff_injective_get.mp hnodup) hij)
  · intro d
    obtain ⟨f, hd, _⟩ := B.cover d
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
    exact ⟨⟨f, i⟩, hi⟩)

end Faces

end Pentagulation.Strip
