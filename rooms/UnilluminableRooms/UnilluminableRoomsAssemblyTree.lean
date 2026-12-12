import UnilluminableRooms.UnilluminableRoomsAssemblySufficiency
import UnilluminableRooms.UnilluminableRoomsAssemblyNecessity

/-!
# Graphs of assemblies: the tree classification

`treeClassification`: a finite tree is a graph of an assembly if and only if it is an induced
subgraph of the square grid (`TreeClassification`).

Necessity is `graphNecessity` (for every graph). Sufficiency: the image `U` of an induced grid
embedding of a tree has no unit square (its four corners would span a 4-cycle), so
`squareFreeOccurs` applies to `gridGraph U ≃g G`.

Scope.  Everything is stated in the combinatorial tile model of `T`.  Graphs containing a unit
square are not classified here: the paper's Example 6.3 (Figure 5(b)) exhibits an assembly whose
graph is the 4-cycle, which is not proved in these files, and `ladderDoesNotOccur` excludes the
`2 × 3` grid.
-/

namespace UnilluminableRooms
namespace Assembly

/-- Being a graph of an assembly is invariant under graph isomorphism. -/
theorem isGraphOfAssembly_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : G ≃g H) (h : IsGraphOfAssembly H) : IsGraphOfAssembly G := by
  obtain ⟨R, S, M, C, hA, φ, ψ, hφψ⟩ := h
  refine ⟨R, S, M, C, hA, ι.toEquiv.trans φ, ι.mapEdgeSet.trans ψ, fun e x y hxy => ?_⟩
  exact hφψ (ι.mapEdgeSet e) (ι x) (ι y) (by
    show Sym2.map ι e.1 = s(ι x, ι y)
    rw [hxy]; rfl)

/-- An induced grid embedding identifies `G` with the grid graph on its image. -/
theorem iso_gridGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℤ × ℤ}
    (hf : Function.Injective f) (hadj : ∀ x y, G.Adj x y ↔ GridAdj (f x) (f y)) :
    Nonempty (G ≃g gridGraph (Finset.univ.image f)) :=
  ⟨{ toEquiv := Equiv.ofBijective
        (fun v => ⟨f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
        ⟨fun a b h => hf (congrArg Subtype.val h), fun u => by
          obtain ⟨v, -, hv⟩ := Finset.mem_image.1 u.2
          exact ⟨v, Subtype.ext hv⟩⟩
     map_rel_iff' := fun {a b} => (hadj a b).symm }⟩

/-- The image of an induced grid embedding of an acyclic graph has no unit square. -/
theorem squareFree_of_acyclic {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {f : V → ℤ × ℤ} (hadj : ∀ x y, G.Adj x y ↔ GridAdj (f x) (f y)) :
    SquareFree (Finset.univ.image f) := by
  rintro g ⟨h0, h1, h2, h3⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h0
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h1
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h2
  obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h3
  have hab : G.Adj a b := (hadj a b).2 (by rw [ha, hb]; simp [GridAdj])
  have hbd : G.Adj b d := (hadj b d).2 (by rw [hb, hd]; simp [GridAdj])
  have hdc : G.Adj d c := (hadj d c).2 (by rw [hd, hc]; simp [GridAdj])
  have hca : G.Adj c a := (hadj c a).2 (by rw [hc, ha]; simp [GridAdj])
  have ne : ∀ {x y : V} {p q : ℤ × ℤ}, f x = p → f y = q → p ≠ q → x ≠ y :=
    fun hx hy hpq hxy => hpq (by rw [← hx, ← hy, hxy])
  have nab : a ≠ b := ne ha hb (by simp [Prod.ext_iff])
  have nac : a ≠ c := ne ha hc (by simp [Prod.ext_iff])
  have nad : a ≠ d := ne ha hd (by simp [Prod.ext_iff])
  have ncd : c ≠ d := ne hc hd (by simp [Prod.ext_iff])
  have ncb : c ≠ b := ne hc hb (by simp [Prod.ext_iff])
  have ndb : d ≠ b := ne hd hb (by simp [Prod.ext_iff])
  rw [SimpleGraph.isAcyclic_iff_subsingleton_path] at hG
  let p : G.Path a b := ⟨.cons hab .nil, by rw [SimpleGraph.Walk.isPath_def]; simp [nab]⟩
  let q : G.Path a b := ⟨.cons hca.symm (.cons hdc.symm (.cons hbd.symm .nil)), by
    rw [SimpleGraph.Walk.isPath_def]; simp [nab, nac, nad, ncd, ncb, ndb]⟩
  have := congrArg (fun r : G.Path a b => r.1.length) ((hG a b).elim p q)
  simp [p, q] at this

/-- (a) A finite tree is a graph of an assembly iff it is an induced subgraph of the grid. -/
theorem treeClassification : TreeClassification := by
  intro V _ G hT
  constructor
  · intro h
    exact (graphNecessity V G h).2
  · rintro ⟨f, hf, hadj⟩
    have := Fintype.ofFinite V
    obtain ⟨ι⟩ := iso_gridGraph hf hadj
    apply isGraphOfAssembly_of_iso ι
    have hc : G.Connected := hT.connected
    apply squareFreeOccurs
    · obtain ⟨v⟩ := hc.nonempty
      exact ⟨f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    · exact ι.connected_iff.1 hc
    · exact squareFree_of_acyclic hT.isAcyclic hadj

end Assembly
end UnilluminableRooms
