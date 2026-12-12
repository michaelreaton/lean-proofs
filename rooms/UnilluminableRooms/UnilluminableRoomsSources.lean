import UnilluminableRooms.UnilluminableRoomsSourcesStatement
import UnilluminableRooms.UnilluminableRoomsSourcesDischarge
import UnilluminableRooms.UnilluminableRoomsBridgeCorners
import UnilluminableRooms.UnilluminableRooms

/-!
# A hole-free lattice room on `T` with `n` sources has at least `12 n` sides

The answer to the lower-bound half of §10, question 3 of arXiv:2611.13226v1, for every `n`.

The proof is a local discharging argument.  Give each boundary A-point `a` the credit
`3 r + l + 2 - f - 3 d`, where `r` and `l` count its full and partial spokes, `f` is `1` if `a`
is flat and `d` counts its partial spokes whose C-point lies in three tiles.

* `Sources.sides_identity`: the credits add up to `N - 12 n`.  This needs no Euler formula:
  along the boundary cycle every C-point lies between one A-point and one B-point, so there are
  as many boundary A-points as B-points of the room.
* `Sources.credit_sum_nonneg`: the credits add up to at least `0`.  The only negative credit is
  `-2`, and each such point is paid `2` by a neighbour across one of its partial spokes;
  otherwise the B-point between them would be interior, or a hole of one or two tiles would
  close the boundary cycle on three or four points.
-/

namespace UnilluminableRooms

open Sources

theorem sources_eq_Src (R : Finset Tile) : {s : Pt | IsSource R s} = ↑(Src R) := by
  ext s
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Src, Aset, Finset.mem_filter, mem_pts]
  constructor
  · rintro ⟨hA, hI⟩
    have hk := (interior_iff hA).1 hI
    exact ⟨⟨⟨_, hk 0, (mem_verts_A hA _).2 ⟨0, rfl⟩⟩, hA⟩, hk⟩
  · rintro ⟨⟨_, hA⟩, hk⟩
    exact ⟨hA, (interior_iff hA).2 hk⟩

/-- **The `12 n` bound.**  A hole-free lattice room on `T` has at least twelve times as many
sides as sources. -/
theorem twelve_mul_sources_le_numSides {R : Finset Tile} (hR : IsRoomOnT R)
    (hP : IsPostSet R ∅) : 12 * {s : Pt | IsSource R s}.encard ≤ numSides R := by
  obtain ⟨L, v, hinj, hbd⟩ := hR.2.2
  have hc : IsBdryCycle R v := ⟨hinj, hbd⟩
  have hid := sides_identity hc hP
  have hnn := credit_sum_nonneg hc hP
  rw [sources_eq_Src, Set.encard_coe_eq_coe_finsetCard, hc.numSides_eq]
  have h : 12 * (Src R).card ≤
      (Finset.univ.filter fun j : Fin (L + 3) => v (j + 1) - v j ≠ v j - v (j - 1)).card := by
    omega
  exact_mod_cast h

theorem twelve_mul_le_of_mem_sideCountsSources {n N : ℕ} (hN : N ∈ sideCountsSources n) :
    12 * n ≤ N := by
  obtain ⟨R, hR, hP, hn, hs⟩ := hN
  have h := twelve_mul_sources_le_numSides hR hP
  rw [hn, hs] at h
  exact_mod_cast h

/-- The geometric and the combinatorial side-count sets are equal (the bridges are proved). -/
theorem geomSideCountsSources_eq (n : ℕ) : geomSideCountsSources n = sideCountsSources n := by
  have hsrc : ∀ R : Finset Tile, {s : Pt | IsAPoint s ∧ toR s ∈ interior (region R)} =
      {s : Pt | IsSource R s} := fun R => by
    ext s
    exact and_congr Iff.rfl (bridgeInterior R s)
  ext N
  constructor
  · rintro ⟨R, hne, hconn, hsimp, hcorn, hn, hs⟩
    have htc := (bridgeConnected R hne).1 hconn
    have hR : IsRoomOnT R := ⟨hne, htc, (bridgeSimple R hne htc).1 hsimp⟩
    refine ⟨R, hR, ⟨by simp, ?_⟩, ?_, ?_⟩
    · intro p hA hp _
      have hmem : toR p ∈ {x | IsGeomCorner (frontier (region R)) x} :=
        hcorn p hA ((bridgeInRoom R p).2 hp)
      rw [bridgeCorners R hR] at hmem
      obtain ⟨q, hq, hqp⟩ := hmem
      rwa [← toR_injective hqp]
    · rw [← hsrc, hn]
    · rw [← hs, bridgeCorners R hR, toR_injective.encard_image]
      rfl
  · rintro ⟨R, hR, hP, hn, hs⟩
    refine ⟨R, hR.1, (bridgeConnected R hR.1).2 hR.2.1, (bridgeSimple R hR.1 hR.2.1).2 hR.2.2,
      ?_, ?_, ?_⟩
    · intro p hA hp
      show toR p ∈ {x | IsGeomCorner (frontier (region R)) x}
      rw [bridgeCorners R hR]
      exact ⟨p, hP.2 p hA ((bridgeInRoom R p).1 hp) (Finset.notMem_empty p), rfl⟩
    · rw [hsrc, hn]
    · rw [bridgeCorners R hR, toR_injective.encard_image]
      exact hs

/-- The geometric form of the bound: the same bound for the paper's rooms in `ℝ²`. -/
theorem twelve_mul_le_of_mem_geomSideCountsSources {n N : ℕ}
    (hN : N ∈ geomSideCountsSources n) : 12 * n ≤ N :=
  twelve_mul_le_of_mem_sideCountsSources ((geomSideCountsSources_eq n) ▸ hN)

#print axioms twelve_mul_sources_le_numSides
#print axioms twelve_mul_le_of_mem_sideCountsSources
#print axioms geomSideCountsSources_eq
#print axioms twelve_mul_le_of_mem_geomSideCountsSources

end UnilluminableRooms
