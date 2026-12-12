import UnilluminableRooms.UnilluminableRoomsLower
import UnilluminableRooms.UnilluminableRoomsWitness

/-!
# Unilluminable rooms on the triangle tiling: the least number of sides with two sources

Question 2 of §10 of de Winter and Tokarsky, *Unilluminable rooms* (arXiv:2611.13226): the
least number of sides of a room on the tiling `T` with two sources (and any number of absorbing
posts).  The answer is `10`, for "at least two" and for "exactly two" sources alike.

The statements are those of `UnilluminableRoomsStatement`.  The combinatorial theorems
`isLeast_sideCounts` and `isLeast_sideCountsTwo` are proved outright.  `geom_isLeast_of_bridges`
gives the same answer for the paper's geometric notions from the five bridge statements of the
statement file.  The bridges are proved in `UnilluminableRoomsBridge*.lean`, and
`UnilluminableRooms/UnilluminableRoomsGeom.lean` puts the two together (`geom_isLeast`, `geom_isLeast_two`).
-/

namespace UnilluminableRooms

/-- **Answer.** The least number of sides of a room on `T` with posts and at least two sources
is `10`. -/
theorem isLeast_sideCounts : IsLeast sideCounts 10 := by
  refine ⟨⟨Witness.R, Witness.P, Witness.room, Witness.posts, Witness.two_sources,
    by rw [Witness.sides]; rfl⟩, ?_⟩
  rintro N ⟨R, P, hR, hP, ⟨s₁, s₂, hne, h1, h2⟩, hN⟩
  exact ten_le_of_two_sources hR hP hne h1 h2 hN

/-- **Answer, exactly two sources.** The least number of sides of a room on `T` with posts and
exactly two sources is `10`. -/
theorem isLeast_sideCountsTwo : IsLeast sideCountsTwo 10 := by
  refine ⟨⟨Witness.R, Witness.P, Witness.room, Witness.posts, Witness.sources_card,
    by rw [Witness.sides]; rfl⟩, ?_⟩
  rintro N ⟨R, P, hR, hP, h2, hN⟩
  obtain ⟨s₁, s₂, hne, hs⟩ := Set.encard_eq_two.1 h2
  have h1 : IsSource R s₁ := by
    have : s₁ ∈ {s | IsSource R s} := by rw [hs]; simp
    exact this
  have h2 : IsSource R s₂ := by
    have : s₂ ∈ {s | IsSource R s} := by rw [hs]; simp
    exact this
  exact ten_le_of_two_sources hR hP hne h1 h2 hN

/-- Whatever the number `k` of posts, a room on `T` with two sources has at least ten sides. -/
theorem ten_le_sideCountsWithPosts (k : ℕ) : ∀ N ∈ sideCountsWithPosts k, 10 ≤ N := by
  rintro N ⟨R, P, hR, hP, -, ⟨s₁, s₂, hne, h1, h2⟩, hN⟩
  exact ten_le_of_two_sources hR hP hne h1 h2 hN

/-- The witness has exactly eleven posts. -/
theorem ten_mem_sideCountsWithPosts_eleven : 10 ∈ sideCountsWithPosts 11 :=
  ⟨Witness.R, Witness.P, Witness.room, Witness.posts, Witness.chk_posts_card,
    Witness.two_sources, by rw [Witness.sides]; rfl⟩

theorem toR_injective : Function.Injective toR := by
  intro p q h
  simp only [toR, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- **The paper's geometric formulation**, assuming the bridges between the geometric notions
and the combinatorial model (see `UnilluminableRoomsStatement`). -/
theorem geom_isLeast_of_bridges (hIn : BridgeInRoom) (hInt : BridgeInterior)
    (hConn : BridgeConnected) (hSimp : BridgeSimple) (hCor : BridgeCorners) :
    IsLeast geomSideCounts 10 := by
  constructor
  · have hne : Witness.R.Nonempty := Witness.room.1
    have hconn := Witness.room.2.1
    refine ⟨Witness.R, Witness.P, hne, (hConn _ hne).2 hconn,
      (hSimp _ hne hconn).2 Witness.room.2.2, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hA, hI⟩ := Witness.posts.1 p hp
      exact ⟨hA, (hInt _ _).2 hI⟩
    · intro p hA hp hnP
      have hmem : toR p ∈ {x | IsGeomCorner (frontier (region Witness.R)) x} := by
        rw [hCor _ Witness.room]
        exact ⟨p, Witness.posts.2 p hA ((hIn _ _).1 hp) hnP, rfl⟩
      exact hmem
    · obtain ⟨s₁, s₂, hne', h1, h2⟩ := Witness.two_sources
      exact ⟨s₁, s₂, hne', h1.1, (hInt _ _).2 h1.2, h2.1, (hInt _ _).2 h2.2⟩
    · rw [hCor _ Witness.room, toR_injective.encard_image]
      have := Witness.sides
      unfold numSides at this
      rw [this]; rfl
  · rintro N ⟨R, P, hne, hconn, hsimp, hP1, hP2, ⟨s₁, s₂, hne', hA1, hI1, hA2, hI2⟩, hN⟩
    have htc := (hConn R hne).1 hconn
    have hR : IsRoomOnT R := ⟨hne, htc, (hSimp R hne htc).1 hsimp⟩
    have hP : IsPostSet R P := by
      refine ⟨fun p hp => ⟨(hP1 p hp).1, (hInt _ _).1 (hP1 p hp).2⟩, fun p hA hp hnP => ?_⟩
      have := hP2 p hA ((hIn _ _).2 hp) hnP
      have hmem : toR p ∈ {x | IsGeomCorner (frontier (region R)) x} := this
      rw [hCor _ hR] at hmem
      obtain ⟨q, hq, hqp⟩ := hmem
      rw [← toR_injective hqp]
      exact hq
    have hsides : numSides R = N := by
      rw [hCor _ hR, toR_injective.encard_image] at hN
      exact hN
    exact ten_le_of_two_sources hR hP hne' ⟨hA1, (hInt _ _).1 hI1⟩ ⟨hA2, (hInt _ _).1 hI2⟩ hsides

end UnilluminableRooms
