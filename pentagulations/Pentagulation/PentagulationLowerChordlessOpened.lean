import Pentagulation.PentagulationLowerChordless
import Pentagulation.PentagulationLowerOpenedDisk

/-!
# The chordless branch for the opened disk of a sphere map

Every hypothesis of `Disk.card_boundaryOfDegree_four_le_twelve` holds for the
opened disk `SphereMap.openedDisk` of a potential counterexample, by lemmas
that already exist: regularity, properness and the chordless tag rule are
`openedDisk_regular`, `openedDisk_proper` and `openedDisk_tagSafe`; the
boundary degrees come from `openedDisk_degree`; and Δ ≤ 3 is
`opened_surplus_add_marked` with `card_rimPentagons` and
`sum_dartDegree_sub_three`. The boundary vertices of degree four are the `n`
pentagons across the marked edges.
-/

namespace Pentagulation.SphereMap

open LowerBridge
open scoped Classical

variable {n p v : ℕ} (M : SphereMap n p v) (hc : ThreeConnected M.graph) (hn : 3 ≤ n)

private theorem openedDisk_degree_cases (x : (M.openedSide hc hn).Verts) :
    ∃ f : Fin p, x.val = some f ∧
      (M.openedDisk hc hn).degree x = if (M.rimCorners f).card = 2 then 4 else 5 := by
  obtain ⟨f, hf⟩ := M.openedSide_vert_some hc hn x
  exact ⟨f, hf, M.openedDisk_degree hc hn x f hf⟩

/-- The boundary vertices of degree four in the opened disk are the `n`
pentagons across the marked edges. -/
theorem opened_card_degree_four :
    ((M.openedDisk hc hn).boundaryOfDegree 4).card = n := by
  let K := M.openedDisk hc hn
  let T := (Finset.univ : Finset (Fin p)).filter fun f => (M.rimCorners f).card = 2
  have hT : T.card = n := by
    have himage : Finset.univ.image (M.acrossMarked hn) = T := by
      ext f
      simpa [T] using M.exists_acrossMarked_iff hc hn f
    rw [← himage, Finset.card_image_of_injective _ (M.acrossMarked_injective hc hn)]
    simp
  refine Eq.trans ?_ hT
  let g (x : (M.openedSide hc hn).Verts) : Fin p := (M.openedSide_vert_some hc hn x).choose
  have hg (x : (M.openedSide hc hn).Verts) : x.val = some (g x) :=
    (M.openedSide_vert_some hc hn x).choose_spec
  refine Finset.card_bij (fun x _ => g x) ?_ ?_ ?_
  · intro x hx
    have h4 := (Finset.mem_filter.mp hx).2
    rw [M.openedDisk_degree hc hn x (g x) (hg x)] at h4
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at h4 with h
    · exact h
    · omega
  · intro x _ y _ h
    exact Subtype.ext ((hg x).trans (h ▸ (hg y).symm))
  · intro f hf
    have h2 : (M.rimCorners f).card = 2 := (Finset.mem_filter.mp hf).2
    obtain ⟨x, hx⟩ := M.exists_openedVertex hc hn f
    have hgx : g x = f := Option.some.inj ((hg x).symm.trans hx)
    refine ⟨x, ?_, hgx⟩
    have hrim : f ∈ M.rimPentagons := by simp [rimPentagons, Finset.card_pos.mp (by omega : 0 < (M.rimCorners f).card)]
    refine Finset.mem_filter.mpr ⟨(K.mem_boundaryVertices x).mpr
      ((M.openedDisk_onBoundary_iff hc hn x).mpr ⟨⟨f, hrim⟩, hx⟩), ?_⟩
    rw [M.openedDisk_degree hc hn x f hx, ite_eq_left_iff]
    exact fun h => (h h2).elim

include hc in
/-- **The chordless branch for sphere maps.** A potential counterexample
(`p < n + 14`) whose opened dual graph has no chord has `n ≤ 12`, given
peeling soundness and the certified rejection of the chordless roots. -/
theorem le_twelve_of_rimChordless (sound : PeelingSound) (roots : RootsRejected)
    (hp : p < n + 14) (hfree : M.RimChordless hn) : n ≤ 12 := by
  have hdeg : ∀ x, (M.openedDisk hc hn).OnBoundary x → (M.openedDisk hc hn).degree x = 4 ∨ (M.openedDisk hc hn).degree x = 5 := by
    intro x _
    obtain ⟨f, -, h⟩ := M.openedDisk_degree_cases hc hn x
    rw [h]
    split_ifs <;> simp
  have hfour := M.opened_card_degree_four hc hn
  obtain ⟨hm, -⟩ := (M.openedDisk hc hn).boundaryLength_eq_four_add_five hdeg
  have hlen := M.opened_boundaryLength hc hn
  have hrim := M.card_rimPentagons hc hn
  have hsur := M.opened_surplus_add_marked hc hn
  have htot := M.sum_dartDegree_sub_three hc
  have hDelta : (M.openedDisk hc hn).surplus + ((M.openedDisk hc hn).boundaryOfDegree 5).card ≤ 3 := by
    omega
  have h := (M.openedDisk hc hn).card_boundaryOfDegree_four_le_twelve sound roots (M.openedDisk_regular hc hn)
    (M.openedDisk_proper hc hn) hdeg (M.openedDisk_tagSafe hc hn hfree) hDelta
  omega

end Pentagulation.SphereMap
