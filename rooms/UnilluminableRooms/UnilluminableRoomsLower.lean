import UnilluminableRooms.UnilluminableRoomsNormal
import UnilluminableRooms.UnilluminableRoomsLeaf00
import UnilluminableRooms.UnilluminableRoomsLeaf01
import UnilluminableRooms.UnilluminableRoomsLeaf10
import UnilluminableRooms.UnilluminableRoomsLeaf11

/-!
# Unilluminable rooms: no room on `T` with at most nine sides has two sources

The kernel-checked searches of the four `Leaf` modules, read through the soundness theorem
`Good.root_sound`, say that every `Good` walk passes `srcCheck`.  A room with posts, at least two
sources and at most nine sides would give a `Good` walk failing it.
-/

namespace UnilluminableRooms

/-- Every normalised closed walk with at most nine turns passes the source check. -/
theorem good_srcCheck {w : ℕ → Pt} {b : ℕ} (hg : Good w b) :
    srcCheck ((List.range b).map w) = true := by
  have hf : b ≤ 19 + 1 := by have := hg.b_le; omega
  obtain ⟨h1, h2, h3, h4⟩ := hg.start
  have hx : (w 0).1 = 0 ∨ (w 0).1 = 1 := by omega
  have hy : (w 0).2 = 0 ∨ (w 0).2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have he : enc (w 0) = 2080 := by unfold enc; rw [hx, hy]; rfl
    exact hg.root_sound (by rw [he]; exact Leaf00.phiOK_T) hf (by rw [he]; exact Leaf00.root)
  · have he : enc (w 0) = 2081 := by unfold enc; rw [hx, hy]; rfl
    exact hg.root_sound (by rw [he]; exact Leaf01.phiOK_T) hf (by rw [he]; exact Leaf01.root)
  · have he : enc (w 0) = 2144 := by unfold enc; rw [hx, hy]; rfl
    exact hg.root_sound (by rw [he]; exact Leaf10.phiOK_T) hf (by rw [he]; exact Leaf10.root)
  · have he : enc (w 0) = 2145 := by unfold enc; rw [hx, hy]; rfl
    exact hg.root_sound (by rw [he]; exact Leaf11.phiOK_T) hf (by rw [he]; exact Leaf11.root)

/-- A room on `T` with posts and two distinct sources has at least ten sides. -/
theorem ten_le_of_two_sources {R : Finset Tile} {P : Finset Pt} (hR : IsRoomOnT R)
    (hP : IsPostSet R P) {s₁ s₂ : Pt} (hne : s₁ ≠ s₂) (h1 : IsSource R s₁)
    (h2 : IsSource R s₂) {N : ℕ} (hN : numSides R = N) : 10 ≤ N := by
  obtain ⟨n, v, hinj, hbd⟩ := hR.2.2
  have hc : IsBdryCycle R v := ⟨hinj, hbd⟩
  rw [hc.numSides_eq, card_turns_eq] at hN
  have hNe : tsum (seqOf v) 1 (n + 3) = N := by exact_mod_cast hN
  by_contra hlt
  obtain ⟨m0, hm0, a, d, hg⟩ := exists_good hc hP (by omega)
  have hsrc := good_srcCheck hg
  have hfalse : srcCheck ((List.range (n + 3)).map
      (fun k => seqOf v (k + m0) - (2 * a, 2 * d))) = false := by
    apply srcCheck_false (s₁ := s₁ - (2 * a, 2 * d)) (s₂ := s₂ - (2 * a, 2 * d))
      (fun h => hne (sub_left_inj.1 h))
    intro s hs
    obtain ⟨t, ht, rfl⟩ : ∃ t, IsSource R t ∧ s = t - (2 * a, 2 * d) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩]
    obtain ⟨hodd, ⟨m1, hm1x, hm1y⟩, ⟨m2, hm2y⟩⟩ := source_facts hc ht
    refine ⟨(isAPoint_sub t a d).2 ht.1,
      ⟨_, vertex_mem hm0 _ m1, by simp only [Prod.fst_sub]; omega⟩,
      ⟨_, vertex_mem hm0 _ m1, by simp only [Prod.snd_sub]; omega⟩,
      ⟨_, vertex_mem hm0 _ m2, by simp only [Prod.snd_sub]; omega⟩, ?_⟩
    unfold starOdd
    rw [List.all_eq_true]
    intro t' ht'
    obtain ⟨hmem, hh⟩ := cand_sub ht'
    rw [colCntL_range _ _ (by omega) hg.wb, cntN_shift _ _ _ _ (fun k => seqOf_per k)]
    have := hodd _ hmem
    rw [hh] at this
    simpa using this
  rw [hsrc] at hfalse
  exact Bool.noConfusion hfalse

end UnilluminableRooms
