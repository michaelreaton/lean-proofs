import UnilluminableRooms.UnilluminableRooms
import UnilluminableRooms.UnilluminableRoomsBridgeCorners

/-! The geometric answer to §10, question 2 of arXiv:2611.13226v1. -/

namespace UnilluminableRooms

/-- The least number of sides of a geometric room on the triangle tiling with at
least two sources and any number of posts is ten. -/
theorem geom_isLeast : IsLeast geomSideCounts 10 :=
  geom_isLeast_of_bridges bridgeInRoom bridgeInterior bridgeConnected bridgeSimple bridgeCorners

#print axioms geom_isLeast

/-- The least number of sides of a geometric room on the triangle tiling with
exactly two sources and any number of posts is ten. -/
theorem geom_isLeast_two : IsLeast geomSideCountsTwo 10 := by
  constructor
  · have hne : Witness.R.Nonempty := Witness.room.1
    have hconn := Witness.room.2.1
    refine ⟨Witness.R, Witness.P, hne, (bridgeConnected _ hne).2 hconn,
      (bridgeSimple _ hne hconn).2 Witness.room.2.2, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨(Witness.posts.1 p hp).1, (bridgeInterior _ _).2 (Witness.posts.1 p hp).2⟩
    · intro p hA hp hnP
      have hmem : toR p ∈ {x | IsGeomCorner (frontier (region Witness.R)) x} := by
        rw [bridgeCorners _ Witness.room]
        exact ⟨p, Witness.posts.2 p hA ((bridgeInRoom _ _).1 hp) hnP, rfl⟩
      exact hmem
    · have h : {s : Pt | IsAPoint s ∧ toR s ∈ interior (region Witness.R)} =
          {s : Pt | IsSource Witness.R s} := by
        ext s
        exact and_congr Iff.rfl (bridgeInterior Witness.R s)
      rw [h]
      exact Witness.sources_card
    · rw [bridgeCorners _ Witness.room, toR_injective.encard_image]
      have := Witness.sides
      unfold numSides at this
      rw [this]; rfl
  · rintro N ⟨R, P, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨s₁, s₂, hne, hs⟩ := Set.encard_eq_two.1 h6
    have m1 : s₁ ∈ {s : Pt | IsAPoint s ∧ toR s ∈ interior (region R)} := by rw [hs]; simp
    have m2 : s₂ ∈ {s : Pt | IsAPoint s ∧ toR s ∈ interior (region R)} := by rw [hs]; simp
    exact geom_isLeast.2 ⟨R, P, h1, h2, h3, h4, h5, ⟨s₁, s₂, hne, m1.1, m1.2, m2.1, m2.2⟩, h7⟩

#print axioms geom_isLeast_two

end UnilluminableRooms
