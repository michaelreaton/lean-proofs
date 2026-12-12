import UnilluminableRooms.UnilluminableRoomsAssemblyLadderTools

/-!
# Graphs of assemblies: the `2 × 3` grid does not occur

`ladderDoesNotOccur`: the grid graph of the `2 × 3` rectangle is not a graph of an assembly
(`LadderDoesNotOccur`).

Let `s, s' = s + 4e` be the sources of the middle edge and `K` its connector. `K` has its centre
`c = s + 2e + b` on one side `b ⊥ e`, and the grid has the full unit squares on both sides, so
`s + 4b, s' + 4b` are sources. `K` owns the tiles through `q = s + 2e` and the B-points
`BL = s + e + b`, `BR = s' - e + b`, and one of its two remaining tiles at `c`; say it lacks the
one at `BL` (`one_side`; the other case is the same statement at `s'`). Then the only tiles of
the room at `BL` are those of `M s` and `K`, and the corner condition at `BL` (`corner_contra`)
forces the wing of `M s` at `s + b` to have `BL` as a vertex. The connector `K₁` of the edge
from `s` to `s + 4b` meets `M s` in a tile edge at `s + 2b`, which lies in that wing; its other
end is then `s + b` (excluded by `no_cnbr_in_conn`) or `BL` (then `K₁` meets `K`).
-/

namespace UnilluminableRooms
namespace Assembly

/-- The corner condition at `BL = s + e + b` fails when the only tiles there are the two tiles
through `s`, the two through `q = s + 2e`, the wing at `s + b` only if it does not contain `BL`
(excluded here), and a tile at `c = s + 2e + b` only if it avoids `c + b`. -/
theorem corner_contra {R : Finset Tile} {x y : ℤ} (hs : x % 2 = 0 ∧ y % 2 = 0) {j bj : Fin 4}
    (hbj : bj = j + 1 ∨ bj = j + 3) (hRs : ∀ T : Tile, (x, y) ∈ T.verts → T ∈ R)
    (T₁ T₂ : Tile) (h1 : T₁ ∈ R) (h2 : T₂ ∈ R) (h12 : T₁ ≠ T₂)
    (hq1 : (x, y) + sc 2 (d4 j) ∈ T₁.verts) (hb1 : (x, y) + d4 j + d4 bj ∈ T₁.verts)
    (hq2 : (x, y) + sc 2 (d4 j) ∈ T₂.verts) (hb2 : (x, y) + d4 j + d4 bj ∈ T₂.verts)
    (hH : ∀ T ∈ R, (x, y) + d4 j + d4 bj ∈ T.verts → (x, y) ∈ T.verts ∨
      (∃ k', k' ≠ bj ∧ (x, y) + d4 k' ∈ T.verts) ∨
      ((x, y) + sc 2 (d4 j) + d4 bj ∈ T.verts ∧ (x, y) + sc 2 (d4 j) + d4 bj + d4 bj ∉ T.verts))
    (hcorner : IsCorner R ((x, y) + d4 j + d4 bj)) : False := by
  rcases hbj with rfl | rfl <;>
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j with rfl | rfl | rfl | rfl
  · -- j = 0, bj = j + 1
    have hBL : (((x, y) + d4 0 + d4 (0 + 1)).1 + ((x, y) + d4 0 + d4 (0 + 1)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 0) = (x, y) + d4 0 + d4 (0 + 1) + d8 7 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 0 + d4 (0 + 1) ∈ T.verts ∧ (x, y) + sc 2 (d4 0) ∈ T.verts) ↔
        T = secP ((x, y) + d4 0 + d4 (0 + 1)) (7 - 1) ∨ T = secP ((x, y) + d4 0 + d4 (0 + 1)) 7 := by
      intro T; rw [hm]; exact both_P hBL 7 T
    have hA : secP ((x, y) + d4 0 + d4 (0 + 1)) (7 - 1) ∈ R ∧ secP ((x, y) + d4 0 + d4 (0 + 1)) 7 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 0 + d4 (0 + 1)) = ![false, false, false, false, true, true, true, true] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 1, bj = j + 1
    have hBL : (((x, y) + d4 1 + d4 (1 + 1)).1 + ((x, y) + d4 1 + d4 (1 + 1)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 1) = (x, y) + d4 1 + d4 (1 + 1) + d8 1 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 1 + d4 (1 + 1) ∈ T.verts ∧ (x, y) + sc 2 (d4 1) ∈ T.verts) ↔
        T = secP ((x, y) + d4 1 + d4 (1 + 1)) (1 - 1) ∨ T = secP ((x, y) + d4 1 + d4 (1 + 1)) 1 := by
      intro T; rw [hm]; exact both_P hBL 1 T
    have hA : secP ((x, y) + d4 1 + d4 (1 + 1)) (1 - 1) ∈ R ∧ secP ((x, y) + d4 1 + d4 (1 + 1)) 1 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 1 + d4 (1 + 1)) = ![true, true, false, false, false, false, true, true] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 2, bj = j + 1
    have hBL : (((x, y) + d4 2 + d4 (2 + 1)).1 + ((x, y) + d4 2 + d4 (2 + 1)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 2) = (x, y) + d4 2 + d4 (2 + 1) + d8 3 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 2 + d4 (2 + 1) ∈ T.verts ∧ (x, y) + sc 2 (d4 2) ∈ T.verts) ↔
        T = secP ((x, y) + d4 2 + d4 (2 + 1)) (3 - 1) ∨ T = secP ((x, y) + d4 2 + d4 (2 + 1)) 3 := by
      intro T; rw [hm]; exact both_P hBL 3 T
    have hA : secP ((x, y) + d4 2 + d4 (2 + 1)) (3 - 1) ∈ R ∧ secP ((x, y) + d4 2 + d4 (2 + 1)) 3 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 2 + d4 (2 + 1)) = ![true, true, true, true, false, false, false, false] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 3, bj = j + 1
    have hBL : (((x, y) + d4 3 + d4 (3 + 1)).1 + ((x, y) + d4 3 + d4 (3 + 1)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 3) = (x, y) + d4 3 + d4 (3 + 1) + d8 5 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 3 + d4 (3 + 1) ∈ T.verts ∧ (x, y) + sc 2 (d4 3) ∈ T.verts) ↔
        T = secP ((x, y) + d4 3 + d4 (3 + 1)) (5 - 1) ∨ T = secP ((x, y) + d4 3 + d4 (3 + 1)) 5 := by
      intro T; rw [hm]; exact both_P hBL 5 T
    have hA : secP ((x, y) + d4 3 + d4 (3 + 1)) (5 - 1) ∈ R ∧ secP ((x, y) + d4 3 + d4 (3 + 1)) 5 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 3 + d4 (3 + 1)) = ![false, false, true, true, true, true, false, false] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 0, bj = j + 3
    have hBL : (((x, y) + d4 0 + d4 (0 + 3)).1 + ((x, y) + d4 0 + d4 (0 + 3)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 0) = (x, y) + d4 0 + d4 (0 + 3) + d8 1 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 0 + d4 (0 + 3) ∈ T.verts ∧ (x, y) + sc 2 (d4 0) ∈ T.verts) ↔
        T = secP ((x, y) + d4 0 + d4 (0 + 3)) (1 - 1) ∨ T = secP ((x, y) + d4 0 + d4 (0 + 3)) 1 := by
      intro T; rw [hm]; exact both_P hBL 1 T
    have hA : secP ((x, y) + d4 0 + d4 (0 + 3)) (1 - 1) ∈ R ∧ secP ((x, y) + d4 0 + d4 (0 + 3)) 1 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 0 + d4 (0 + 3)) = ![true, true, true, true, false, false, false, false] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 1, bj = j + 3
    have hBL : (((x, y) + d4 1 + d4 (1 + 3)).1 + ((x, y) + d4 1 + d4 (1 + 3)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 1) = (x, y) + d4 1 + d4 (1 + 3) + d8 3 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 1 + d4 (1 + 3) ∈ T.verts ∧ (x, y) + sc 2 (d4 1) ∈ T.verts) ↔
        T = secP ((x, y) + d4 1 + d4 (1 + 3)) (3 - 1) ∨ T = secP ((x, y) + d4 1 + d4 (1 + 3)) 3 := by
      intro T; rw [hm]; exact both_P hBL 3 T
    have hA : secP ((x, y) + d4 1 + d4 (1 + 3)) (3 - 1) ∈ R ∧ secP ((x, y) + d4 1 + d4 (1 + 3)) 3 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 1 + d4 (1 + 3)) = ![false, false, true, true, true, true, false, false] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 2, bj = j + 3
    have hBL : (((x, y) + d4 2 + d4 (2 + 3)).1 + ((x, y) + d4 2 + d4 (2 + 3)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 2) = (x, y) + d4 2 + d4 (2 + 3) + d8 5 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 2 + d4 (2 + 3) ∈ T.verts ∧ (x, y) + sc 2 (d4 2) ∈ T.verts) ↔
        T = secP ((x, y) + d4 2 + d4 (2 + 3)) (5 - 1) ∨ T = secP ((x, y) + d4 2 + d4 (2 + 3)) 5 := by
      intro T; rw [hm]; exact both_P hBL 5 T
    have hA : secP ((x, y) + d4 2 + d4 (2 + 3)) (5 - 1) ∈ R ∧ secP ((x, y) + d4 2 + d4 (2 + 3)) 5 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 2 + d4 (2 + 3)) = ![false, false, false, false, true, true, true, true] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
    rw [bits] at hcorner
    exact absurd hcorner (by decide)
  · -- j = 3, bj = j + 3
    have hBL : (((x, y) + d4 3 + d4 (3 + 3)).1 + ((x, y) + d4 3 + d4 (3 + 3)).2) % 2 = 0 := by simp [d4]; omega
    rw [corner_P R hBL] at hcorner
    have hm : (x, y) + sc 2 (d4 3) = (x, y) + d4 3 + d4 (3 + 3) + d8 7 := by simp [d4, d8, sc]; omega
    have hboth : ∀ T : Tile, ((x, y) + d4 3 + d4 (3 + 3) ∈ T.verts ∧ (x, y) + sc 2 (d4 3) ∈ T.verts) ↔
        T = secP ((x, y) + d4 3 + d4 (3 + 3)) (7 - 1) ∨ T = secP ((x, y) + d4 3 + d4 (3 + 3)) 7 := by
      intro T; rw [hm]; exact both_P hBL 7 T
    have hA : secP ((x, y) + d4 3 + d4 (3 + 3)) (7 - 1) ∈ R ∧ secP ((x, y) + d4 3 + d4 (3 + 3)) 7 ∈ R := by
      rcases (hboth T₁).1 ⟨hb1, hq1⟩ with rfl | rfl <;> rcases (hboth T₂).1 ⟨hb2, hq2⟩ with rfl | rfl
      · exact absurd rfl h12
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact absurd rfl h12
    have bits : bitsP R ((x, y) + d4 3 + d4 (3 + 3)) = ![true, true, false, false, false, false, true, true] := by
      funext k
      rcases (by decide : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hRs _ (by rw [mem_secP hBL]; simp [d4, d8, Prod.ext_iff] <;> omega)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = false; rw [decide_eq_false_iff_not]
        intro h
        rcases hH _ h ((mem_secP hBL _ _).2 (Or.inl rfl)) with h1 | ⟨k', hk', h2⟩ | ⟨h3, h4⟩
        · rw [mem_secP hBL] at h1; simp [d4, d8, Prod.ext_iff] at h1 <;> omega
        · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k' with rfl | rfl | rfl | rfl <;>
            first
            | exact hk' (by decide)
            | (rw [mem_secP hBL] at h2; simp [d4, d8, Prod.ext_iff] at h2 <;> omega)
        · first
          | (rw [mem_secP hBL] at h3; simp [d4, d8, sc, Prod.ext_iff] at h3 <;> omega)
          | (exact absurd (by rw [mem_secP hBL]; simp [d4, d8, sc, Prod.ext_iff] <;> omega) h4)
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.1
      · show decide (_ ∈ R) = true; rw [decide_eq_true_eq]
        exact hA.2
    rw [bits] at hcorner
    exact absurd hcorner (by decide)

/-! ### Arithmetic of one face -/

section Face

variable {s : Pt} (hs : s.1 % 2 = 0 ∧ s.2 % 2 = 0) {j bj : Fin 4} (hbj : bj = j + 1 ∨ bj = j + 3)

theorem four_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide

include hs hbj in
theorem face_centre {c₀ : Pt} (hc₀ : (c₀.1 + c₀.2) % 2 = 1)
    (h1 : c₀.1 - (s + sc 2 (d4 j)).1 ≤ 1 ∧ (s + sc 2 (d4 j)).1 - c₀.1 ≤ 1 ∧
      c₀.2 - (s + sc 2 (d4 j)).2 ≤ 1 ∧ (s + sc 2 (d4 j)).2 - c₀.2 ≤ 1)
    (h2 : c₀.1 - (s + d4 j + d4 bj).1 ≤ 1 ∧ (s + d4 j + d4 bj).1 - c₀.1 ≤ 1 ∧
      c₀.2 - (s + d4 j + d4 bj).2 ≤ 1 ∧ (s + d4 j + d4 bj).2 - c₀.2 ≤ 1) :
    c₀ = s + sc 2 (d4 j) + d4 bj ∨ c₀ = s + d4 j := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := c₀
  simp only at hs hc₀
  rcases hbj with rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [d4, sc, Prod.ext_iff] at h1 h2 ⊢ <;> omega

include hs hbj in
theorem face_BL_not_A : ¬ IsAPoint (s + d4 j + d4 bj) := by
  rw [isA_iff]
  obtain ⟨x, y⟩ := s
  simp only at hs
  rcases hbj with rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [d4] <;> omega

include hbj in
theorem face_BL_not_far : ¬ ModAt (s + sc 4 (d4 j)) (s + d4 j + d4 bj) := by
  obtain ⟨x, y⟩ := s
  rcases hbj with rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [ModAt, d4, sc] <;> omega

include hbj in
theorem face_dirs_ne : sc 4 (d4 bj) ≠ sc 4 (d4 j) := by
  rcases hbj with rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [d4, sc]

theorem sc4d4_ne_zero (k : Fin 4) : sc 4 (d4 k) ≠ 0 := by
  rcases four_cases k with rfl | rfl | rfl | rfl <;> simp [d4, sc]

theorem side_contact (k : Fin 4) {q : Pt} (h : ModAt s q ∧ ModAt (s + sc 4 (d4 k)) q) :
    q = s + sc 2 (d4 k) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := q
  rcases four_cases k with rfl | rfl | rfl | rfl <;> simp [ModAt, d4, sc, Prod.ext_iff] at h ⊢ <;>
    omega

theorem side_far (k : Fin 4) {s : Pt}
    (h : s.1 - (s + sc 2 (d4 k)).1 ≤ 1 ∧ (s + sc 2 (d4 k)).1 - s.1 ≤ 1 ∧
      s.2 - (s + sc 2 (d4 k)).2 ≤ 1 ∧ (s + sc 2 (d4 k)).2 - s.2 ≤ 1) : False := by
  obtain ⟨x, y⟩ := s
  rcases four_cases k with rfl | rfl | rfl | rfl <;> simp [d4, sc] at h <;> omega

theorem side_wing (k k' : Fin 4) {s : Pt}
    (h : (s + d4 k').1 - (s + sc 2 (d4 k)).1 ≤ 1 ∧ (s + sc 2 (d4 k)).1 - (s + d4 k').1 ≤ 1 ∧
      (s + d4 k').2 - (s + sc 2 (d4 k)).2 ≤ 1 ∧ (s + sc 2 (d4 k)).2 - (s + d4 k').2 ≤ 1) :
    k' = k := by
  obtain ⟨x, y⟩ := s
  rcases four_cases k with rfl | rfl | rfl | rfl <;> rcases four_cases k' with rfl | rfl | rfl | rfl <;>
    simp [d4, sc] at h ⊢ <;> omega

include hbj in
theorem face_three_ne :
    s + d4 bj ≠ s + d4 j + d4 bj ∧ s + d4 bj ≠ s + sc 2 (d4 bj) ∧
      s + d4 j + d4 bj ≠ s + sc 2 (d4 bj) := by
  obtain ⟨x, y⟩ := s
  rcases hbj with rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [d4, sc]

end Face

/-! ### One side of the middle edge -/

section

variable {R : Finset Tile} {S : Finset Pt} {M : Pt → Finset Tile} {C : Finset (Finset Tile)}

theorem close_of {t : Tile} {a b : Pt} (ha : a ∈ t.verts) (hb : b ∈ t.verts) :
    a.1 - b.1 ≤ 1 ∧ b.1 - a.1 ≤ 1 ∧ a.2 - b.2 ≤ 1 ∧ b.2 - a.2 ≤ 1 := verts_close ha hb

/-- The connector `K` of the edge from `s` to `s + 4e`, centred on the side `b`, contains the
tile through `q = s + 2e` and `BL = s + e + b`; if it lacks its tile through `BL` and `c + b`, and
`s + 4b` is a source, there is no assembly. -/
theorem one_side (hA : IsAssembly R S M C) {s : Pt} (hs : s ∈ S) {j bj : Fin 4}
    (hbj : bj = j + 1 ∨ bj = j + 3) (hs' : s + sc 4 (d4 j) ∈ S) (ht : s + sc 4 (d4 bj) ∈ S)
    {K : Finset Tile} (hK : K ∈ C) (hJ : Joins M K s (s + sc 4 (d4 j)))
    (hE : MeetsInEdge K (M s) (s + sc 2 (d4 j)) (s + d4 j + d4 bj))
    (hX4 : ∀ T ∈ K,
      ¬ (s + d4 j + d4 bj ∈ T.verts ∧ s + sc 2 (d4 j) + d4 bj + d4 bj ∈ T.verts)) :
    False := by
  obtain ⟨hAs, w, hw, hM⟩ := hA.module s hs
  have hsev : s.1 % 2 = 0 ∧ s.2 % 2 = 0 := (isA_iff s).1 hAs
  obtain ⟨-, -, ⟨T₇, hT₇K, hq7, hb7⟩, ⟨T₆, hT₆M, hq6, hb6⟩⟩ := hE
  -- the centre of `K` is `c = s + 2e + b`
  obtain ⟨c₀, hc₀, hcv⟩ := conn_cv (hA.connector K hK)
  have hm7 : c₀ ∈ T₇.verts := by rw [← hcv T₇ hT₇K]; exact cv_mem T₇
  have hc₀eq : c₀ = s + sc 2 (d4 j) + d4 bj := by
    rcases face_centre hsev hbj hc₀ (close_of hm7 hq7) (close_of hm7 hb7) with h | h
    · exact h
    · exact absurd (h ▸ hm7) (no_cnbr_in_conn hA hs hK hT₇K j)
  have hKc : ∀ T ∈ K, s + sc 2 (d4 j) + d4 bj ∈ T.verts := fun T hT => by
    rw [← hc₀eq, ← hcv T hT]; exact cv_mem T
  have hBLK : InRoom K (s + d4 j + d4 bj) := ⟨T₇, hT₇K, hb7⟩
  -- only `M s` and `K` have `BL` as a point
  have honlyBL : ∀ u ∈ S, InRoom (M u) (s + d4 j + d4 bj) → u = s := by
    intro u hu hin
    rcases meets_only_pair hA hK hs hs' hJ hu ⟨_, hBLK, hin⟩ with h | h
    · exact h
    · exfalso
      rw [h, inRoom_module (hA.module _ hs')] at hin
      exact face_BL_not_far hbj hin
  have hpieces : ∀ T ∈ R, s + d4 j + d4 bj ∈ T.verts → T ∈ M s ∨ T ∈ K := by
    intro T hT hBT
    rcases (hA.union T).1 hT with ⟨u, hu, hTu⟩ | ⟨K', hK', hTK'⟩
    · left
      have hu' := honlyBL u hu ⟨T, hTu, hBT⟩
      rw [hu'] at hTu
      exact hTu
    · right
      by_cases hKK : K = K'
      · rw [hKK]; exact hTK'
      · exact absurd ⟨_, hBLK, ⟨T, hTK', hBT⟩⟩ (hA.no_other_kk K hK K' hK' hKK)
  -- the corner condition at `BL` puts `BL` on the wing at `s + b`
  have hwBL : s + d4 j + d4 bj ∈ (w bj).verts := by
    by_contra hnot
    have hRs : ∀ T : Tile, s ∈ T.verts → T ∈ R := fun T h =>
      (hA.union T).2 (Or.inl ⟨s, hs, (hM T).2 (Or.inl h)⟩)
    have hcorner : IsCorner R (s + d4 j + d4 bj) := hA.room.2 _ (face_BL_not_A hsev hbj)
      ⟨T₇, (hA.union _).2 (Or.inr ⟨K, hK, hT₇K⟩), hb7⟩
    have h67 : T₆ ≠ T₇ := fun h =>
      Finset.disjoint_left.1 (hA.disj_mk s hs K hK) hT₆M (h ▸ hT₇K)
    have hH : ∀ T ∈ R, s + d4 j + d4 bj ∈ T.verts → s ∈ T.verts ∨
        (∃ k', k' ≠ bj ∧ s + d4 k' ∈ T.verts) ∨
        (s + sc 2 (d4 j) + d4 bj ∈ T.verts ∧ s + sc 2 (d4 j) + d4 bj + d4 bj ∉ T.verts) := by
      intro T hT hBT
      rcases hpieces T hT hBT with hTM | hTK
      · rcases (hM T).1 hTM with h | ⟨k', rfl⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨k', fun h => hnot (h ▸ hBT), ?_⟩)
          rw [← cNbr_eq]; exact (hw k').1
      · exact Or.inr (Or.inr ⟨hKc T hTK, fun h => hX4 T hTK ⟨hBT, h⟩⟩)
    have hR6 : T₆ ∈ R := (hA.union _).2 (Or.inl ⟨s, hs, hT₆M⟩)
    have hR7 : T₇ ∈ R := (hA.union _).2 (Or.inr ⟨K, hK, hT₇K⟩)
    obtain ⟨x, y⟩ := s
    exact corner_contra hsev hbj hRs T₆ T₇ hR6 hR7 h67 hq6 hb6 hq7 hb7 hH hcorner
  -- the connector `K₁` of the edge from `s` to `t = s + 4b`
  have hst : s ≠ s + sc 4 (d4 bj) := fun h =>
    sc4d4_ne_zero bj (add_left_cancel (h.symm.trans (add_zero s).symm))
  obtain ⟨K₁, hK₁, hJ₁⟩ := hA.no_other_mm s hs _ ht hst (meets_of_diff hA hs ht rfl)
  have hKK₁ : K ≠ K₁ := by
    rintro rfl
    rcases meets_only_pair hA hK hs hs' hJ ht hJ₁.2.2 with h | h
    · exact hst h.symm
    · exact face_dirs_ne hbj (add_left_cancel h)
  obtain ⟨s₁, -, s₂, -, -, q₁, p₁, p₂, -, hE1, hE2, hX, honly₁⟩ := hA.contact K₁ hK₁
  obtain ⟨p, hEp, hq₁⟩ : ∃ p, MeetsInEdge K₁ (M s) q₁ p ∧
      (InRoom (M s) q₁ ∧ InRoom (M (s + sc 4 (d4 bj))) q₁) := by
    rcases honly₁ s hs hJ₁.2.1 with h1 | h1 <;> rcases honly₁ _ ht hJ₁.2.2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hst
    · rw [← h1] at hE1 hX; rw [← h2] at hX; exact ⟨p₁, hE1, (hX q₁).2 rfl⟩
    · rw [← h1] at hE2 hX; rw [← h2] at hX; exact ⟨p₂, hE2, ((hX q₁).2 rfl).symm⟩
    · exact absurd (h1.trans h2.symm) hst
  rw [inRoom_module (hA.module _ hs), inRoom_module (hA.module _ ht)] at hq₁
  have hq₁eq := side_contact bj hq₁
  subst hq₁eq
  obtain ⟨hqp, -, ⟨T₁, hT₁K, -, hp1⟩, ⟨T, hTM, hqT, hpT⟩⟩ := hEp
  rcases (hM T).1 hTM with hsT | ⟨k', rfl⟩
  · exact side_far bj (close_of hsT hqT)
  · have hk' : k' = bj := side_wing bj k' (close_of (by rw [← cNbr_eq]; exact (hw k').1) hqT)
    subst hk'
    obtain ⟨n1, n2, n3⟩ := face_three_ne (s := s) hbj
    have hcn : s + d4 k' ∈ (w k').verts := by rw [← cNbr_eq]; exact (hw k').1
    rcases mem_of_three n1 n2 n3 hcn hwBL hqT hpT with h | h | h
    · rw [h] at hp1; exact no_cnbr_in_conn hA hs hK₁ hT₁K k' hp1
    · rw [h] at hp1; exact hA.no_other_kk K hK K₁ hK₁ hKK₁ ⟨_, hBLK, ⟨T₁, hT₁K, hp1⟩⟩
    · exact hqp h.symm

end

/-! ### The middle edge -/

section Middle

variable {s : Pt} {a bb : Fin 4} (hb : bb = a + 1 ∨ bb = a + 3)

/-- Closeness in both coordinates (vertices of one tile). -/
def Close (p r : Pt) : Prop := p.1 - r.1 ≤ 1 ∧ r.1 - p.1 ≤ 1 ∧ p.2 - r.2 ≤ 1 ∧ r.2 - p.2 ≤ 1

include hb in
theorem side_point {p : Pt} (h1 : Close p (s + d4 a)) (h2 : Close p (s + sc 2 (d4 a)))
    (h3 : ModAt s p) (h4 : p ≠ s + sc 2 (d4 a)) :
    p = s + d4 a ∨ p = s + d4 a + d4 bb ∨ p = s + d4 a + d4 (bb + 2) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := p
  rcases hb with rfl | rfl <;> rcases four_cases a with rfl | rfl | rfl | rfl <;>
    simp [Close, ModAt, d4, sc, Prod.ext_iff] at h1 h2 h3 h4 ⊢ <;> omega

include hb in
theorem far_point {p : Pt} (h1 : Close p (s + sc 2 (d4 a) + d4 bb))
    (h2 : Close p (s + sc 2 (d4 a))) (h3 : ModAt (s + sc 4 (d4 a)) p)
    (h4 : p ≠ s + sc 2 (d4 a)) :
    p = s + sc 4 (d4 a) + d4 (a + 2) + d4 bb ∨ p = s + sc 4 (d4 a) + d4 (a + 2) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := p
  rcases hb with rfl | rfl <;> rcases four_cases a with rfl | rfl | rfl | rfl <;>
    simp [Close, ModAt, d4, sc, Prod.ext_iff] at h1 h2 h3 h4 ⊢ <;> omega

theorem back_eq (a : Fin 4) (s : Pt) : s + sc 4 (d4 a) + sc 4 (d4 (a + 2)) = s := by
  obtain ⟨x, y⟩ := s
  rcases four_cases a with rfl | rfl | rfl | rfl <;> simp [d4, sc]

theorem mid_eq (a : Fin 4) (s : Pt) :
    s + sc 4 (d4 a) + sc 2 (d4 (a + 2)) = s + sc 2 (d4 a) := by
  obtain ⟨x, y⟩ := s
  rcases four_cases a with rfl | rfl | rfl | rfl <;> simp [d4, sc] <;> ring_nf

include hb in
theorem perp_back : bb = a + 2 + 1 ∨ bb = a + 2 + 3 := by
  have : ∀ a bb : Fin 4, bb = a + 1 ∨ bb = a + 3 → bb = a + 2 + 1 ∨ bb = a + 2 + 3 := by decide
  exact this a bb hb

include hb in
/-- The five points `c, q, BL, BR, c + b` of the face, as needed. -/
theorem five_ne :
    let q := s + sc 2 (d4 a)
    let c := q + d4 bb
    let BL := s + d4 a + d4 bb
    let BR := s + sc 4 (d4 a) + d4 (a + 2) + d4 bb
    c ≠ q ∧ c ≠ BL ∧ q ≠ BL ∧ c ≠ BR ∧ q ≠ BR ∧ BR ≠ c ∧ BR ≠ q ∧ BR ≠ BL ∧
      c + d4 bb ≠ c ∧ c + d4 bb ≠ q ∧ c + d4 bb ≠ BL ∧ c + d4 bb ≠ BR ∧ BL ≠ c ∧
      BL ≠ BR ∧ BR ≠ c + d4 bb := by
  intro q c BL BR
  obtain ⟨x, y⟩ := s
  rcases hb with rfl | rfl <;> rcases four_cases a with rfl | rfl | rfl | rfl <;>
    simp [q, c, BL, BR, d4, sc] <;> omega

end Middle

theorem notin_of_three {t : Tile} {a b c x : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) (hc : c ∈ t.verts) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxc : x ≠ c) : x ∉ t.verts := fun hx => by
  rcases mem_of_three hab hac hbc ha hb hc hx with h | h | h
  exacts [hxa h, hxb h, hxc h]

section

variable {R : Finset Tile} {S : Finset Pt} {M : Pt → Finset Tile} {C : Finset (Finset Tile)}

theorem edge_contact (hA : IsAssembly R S M C) {K : Finset Tile} (hK : K ∈ C) {s : Pt}
    (hs : s ∈ S) {a : Fin 4} (hs' : s + sc 4 (d4 a) ∈ S)
    (hJ : Joins M K s (s + sc 4 (d4 a))) :
    ∃ p p', MeetsInEdge K (M s) (s + sc 2 (d4 a)) p ∧
      MeetsInEdge K (M (s + sc 4 (d4 a))) (s + sc 2 (d4 a)) p' := by
  obtain ⟨s₁, -, s₂, -, -, q, p₁, p₂, -, hE1, hE2, hX, honly⟩ := hA.contact K hK
  have hne : s ≠ s + sc 4 (d4 a) := fun h =>
    sc4d4_ne_zero a (add_left_cancel (h.symm.trans (add_zero s).symm))
  have key : ModAt s q ∧ ModAt (s + sc 4 (d4 a)) q →
      q = s + sc 2 (d4 a) := side_contact a
  rcases honly s hs hJ.2.1 with h1 | h1 <;> rcases honly _ hs' hJ.2.2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [← h1] at hE1 hX; rw [← h2] at hE2 hX
    have hq := (hX q).2 rfl
    rw [inRoom_module (hA.module _ hs), inRoom_module (hA.module _ hs')] at hq
    rw [key hq] at hE1 hE2
    exact ⟨p₁, p₂, hE1, hE2⟩
  · rw [← h1] at hE2 hX; rw [← h2] at hE1 hX
    have hq := (hX q).2 rfl
    rw [inRoom_module (hA.module _ hs'), inRoom_module (hA.module _ hs)] at hq
    rw [key hq.symm] at hE1 hE2
    exact ⟨p₂, p₁, hE2, hE1⟩
  · exact absurd (h1.trans h2.symm) hne

/-- The connector of an edge with full unit squares on its side `bb` is impossible. -/
theorem middle_side (hA : IsAssembly R S M C) {s : Pt} (hs : s ∈ S) {a bb : Fin 4}
    (hb : bb = a + 1 ∨ bb = a + 3) (hs' : s + sc 4 (d4 a) ∈ S) (ht : s + sc 4 (d4 bb) ∈ S)
    (ht' : s + sc 4 (d4 a) + sc 4 (d4 bb) ∈ S) {K : Finset Tile} (hK : K ∈ C)
    (hJ : Joins M K s (s + sc 4 (d4 a)))
    (hE : MeetsInEdge K (M s) (s + sc 2 (d4 a)) (s + d4 a + d4 bb)) {p' : Pt}
    (hE' : MeetsInEdge K (M (s + sc 4 (d4 a))) (s + sc 2 (d4 a)) p') : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
    five_ne (s := s) hb
  have hE0 := hE
  obtain ⟨-, -, ⟨T₇, hT₇K, hq7, hb7⟩, -⟩ := hE0
  obtain ⟨hqp', hcom', ⟨T₂, hT₂K, hq2, hp2⟩, hM2⟩ := hE'
  have hsev : s.1 % 2 = 0 ∧ s.2 % 2 = 0 := (isA_iff s).1 (hA.module s hs).1
  -- the centre of `K`
  obtain ⟨c₀, hc₀, hcv⟩ := conn_cv (hA.connector K hK)
  have hm7 : c₀ ∈ T₇.verts := by rw [← hcv T₇ hT₇K]; exact cv_mem T₇
  have hc₀eq : c₀ = s + sc 2 (d4 a) + d4 bb := by
    rcases face_centre hsev hb hc₀ (close_of hm7 hq7) (close_of hm7 hb7) with h | h
    · exact h
    · exact absurd (h ▸ hm7) (no_cnbr_in_conn hA hs hK hT₇K a)
  have hKc : ∀ T ∈ K, s + sc 2 (d4 a) + d4 bb ∈ T.verts := fun T hT => by
    rw [← hc₀eq, ← hcv T hT]; exact cv_mem T
  -- the other contact point is `BR`
  have hp'M : ModAt (s + sc 4 (d4 a)) p' := by
    rw [← inRoom_module (hA.module _ hs')]; exact ((hcom' p').2 (Or.inr rfl)).2
  have hp'eq : p' = s + sc 4 (d4 a) + d4 (a + 2) + d4 bb := by
    rcases far_point hb (close_of hp2 (hKc T₂ hT₂K)) (close_of hp2 hq2) hp'M
      (fun h => hqp' h.symm) with h | h
    · exact h
    · exact absurd (h ▸ hp2) (no_cnbr_in_conn hA hs' hK hT₂K (a + 2))
  subst hp'eq
  -- `K` lacks one of its tiles through `c + b`
  by_cases hX4 : ∀ T ∈ K,
      ¬ (s + d4 a + d4 bb ∈ T.verts ∧ s + sc 2 (d4 a) + d4 bb + d4 bb ∈ T.verts)
  · exact one_side hA hs hb hs' ht hK hJ hE hX4
  by_cases hX3 : ∀ T ∈ K, ¬ (s + sc 4 (d4 a) + d4 (a + 2) + d4 bb ∈ T.verts ∧
      s + sc 2 (d4 a) + d4 bb + d4 bb ∈ T.verts)
  · -- the same statement at `s' = s + 4e`, looking back along `-e`
    have hs'' : s + sc 4 (d4 a) + sc 4 (d4 (a + 2)) ∈ S := by rw [back_eq]; exact hs
    have ht'' : s + sc 4 (d4 a) + sc 4 (d4 bb) ∈ S := ht'
    have hJ' : Joins M K (s + sc 4 (d4 a)) (s + sc 4 (d4 a) + sc 4 (d4 (a + 2))) := by
      rw [back_eq]; exact ⟨hJ.1.symm, hJ.2.2, hJ.2.1⟩
    have hE'' : MeetsInEdge K (M (s + sc 4 (d4 a))) (s + sc 4 (d4 a) + sc 2 (d4 (a + 2)))
        (s + sc 4 (d4 a) + d4 (a + 2) + d4 bb) := by
      rw [mid_eq]; exact ⟨hqp', hcom', ⟨T₂, hT₂K, hq2, hp2⟩, hM2⟩
    refine one_side hA hs' (perp_back hb) hs'' ht'' hK hJ' hE'' ?_
    rw [mid_eq]; exact hX3
  -- otherwise `K` has four tiles
  push Not at hX4 hX3
  obtain ⟨X4, hX4K, hX4a, hX4b⟩ := hX4
  obtain ⟨X3, hX3K, hX3a, hX3b⟩ := hX3
  obtain ⟨c', -, -, t₁, t₂, t₃, -, -, -, -, -, -, hcover⟩ := conn_centre (hA.connector K hK)
  have hc7 := hKc T₇ hT₇K
  have hc2 := hKc T₂ hT₂K
  have hc4 := hKc X4 hX4K
  have hc3 := hKc X3 hX3K
  refine four_in_three (hcover T₇ hT₇K) (hcover T₂ hT₂K) (hcover X4 hX4K) (hcover X3 hX3K)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; rw [← h] at hp2
    exact notin_of_three n1 n2 n3 hc7 hq7 hb7 n6 n7 n8 hp2
  · intro h; rw [← h] at hX4b
    exact notin_of_three n1 n2 n3 hc7 hq7 hb7 n9 n10 n11 hX4b
  · intro h; rw [← h] at hX3b
    exact notin_of_three n1 n2 n3 hc7 hq7 hb7 n9 n10 n11 hX3b
  · intro h; rw [← h] at hX4b
    exact notin_of_three n1 n4 n5 hc2 hq2 hp2 n9 n10 n12 hX4b
  · intro h; rw [← h] at hX3b
    exact notin_of_three n1 n4 n5 hc2 hq2 hp2 n9 n10 n12 hX3b
  · intro h; rw [← h] at hX3a
    exact notin_of_three n2 (Ne.symm n9) (Ne.symm n11) hc4 hX4a hX4b n6 n8 n15 hX3a

end

/-! ### The `2 × 3` grid -/

theorem sq_dirs : ∀ a b c d : Fin 4, ¬ (d4 a + d4 b + d4 c + d4 d = 0 ∧ d4 a + d4 b ≠ 0 ∧
    d4 b + d4 c ≠ 0 ∧ ¬ ((b = a + 1 ∨ b = a + 3) ∧ d4 d = -d4 b)) := by decide

theorem opp_dirs : ∀ a b₁ b₂ : Fin 4, ¬ ((b₁ = a + 1 ∨ b₁ = a + 3) ∧ (b₂ = a + 1 ∨ b₂ = a + 3) ∧
    b₁ ≠ b₂ ∧ b₂ ≠ b₁ + 2) := by decide

theorem opp_perp : ∀ a b : Fin 4, (b = a + 1 ∨ b = a + 3) → (b + 2 = a + 1 ∨ b + 2 = a + 3) := by
  decide

/-- A unit square of sources: the four steps of a 4-cycle of distinct sources. -/
theorem square_of_cycle {p₀ p₁ p₂ p₃ : Pt} {a b c d : Fin 4} (h₁ : p₁ = p₀ + sc 4 (d4 a))
    (h₂ : p₂ = p₁ + sc 4 (d4 b)) (h₃ : p₃ = p₂ + sc 4 (d4 c)) (h₀ : p₀ = p₃ + sc 4 (d4 d))
    (n₀₂ : p₀ ≠ p₂) (n₁₃ : p₁ ≠ p₃) :
    (b = a + 1 ∨ b = a + 3) ∧ p₃ = p₀ + sc 4 (d4 b) := by
  have hsum : d4 a + d4 b + d4 c + d4 d = 0 := by
    rw [h₃, h₂, h₁] at h₀
    simp only [sc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h₀ ⊢
    omega
  have hab : d4 a + d4 b ≠ 0 := by
    intro h; apply n₀₂; rw [h₂, h₁]
    simp only [sc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h ⊢
    omega
  have hbc : d4 b + d4 c ≠ 0 := by
    intro h; apply n₁₃; rw [h₃, h₂]
    simp only [sc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h ⊢
    omega
  by_cases hk : (b = a + 1 ∨ b = a + 3) ∧ d4 d = -d4 b
  · refine ⟨hk.1, ?_⟩
    have hd := hk.2
    rw [h₀]
    simp only [sc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hd ⊢
    omega
  · exact absurd ⟨hsum, hab, hbc, hk⟩ (sq_dirs a b c d)

/-- (c), second half: the `2 × 3` grid is not a graph of an assembly. -/
theorem ladderDoesNotOccur : LadderDoesNotOccur := by
  rintro ⟨R, S, M, C, hA, φ, ψ, hφψ⟩
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ ladder := by simp [ladder]
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ ladder := by simp [ladder]
  have h20 : ((2 : ℤ), (0 : ℤ)) ∈ ladder := by simp [ladder]
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ ladder := by simp [ladder]
  have h11 : ((1 : ℤ), (1 : ℤ)) ∈ ladder := by simp [ladder]
  have h21 : ((2 : ℤ), (1 : ℤ)) ∈ ladder := by simp [ladder]
  have D : ∀ {x y : ladder}, GridAdj x.1 y.1 → ∃ k, (φ y).1 = (φ x).1 + sc 4 (d4 k) :=
    fun h => adj_diff hA φ ψ hφψ h
  have inj : ∀ {x y : ladder}, x.1 ≠ y.1 → (φ x).1 ≠ (φ y).1 := fun h e =>
    h (congrArg Subtype.val (φ.injective (Subtype.ext e)))
  obtain ⟨a, ha⟩ := D (x := ⟨_, h10⟩) (y := ⟨_, h11⟩) (by simp [GridAdj])
  obtain ⟨b₁, hb₁⟩ := D (x := ⟨_, h11⟩) (y := ⟨_, h01⟩) (by simp [GridAdj])
  obtain ⟨c₁, hc₁⟩ := D (x := ⟨_, h01⟩) (y := ⟨_, h00⟩) (by simp [GridAdj])
  obtain ⟨d₁, hd₁⟩ := D (x := ⟨_, h00⟩) (y := ⟨_, h10⟩) (by simp [GridAdj])
  obtain ⟨b₂, hb₂⟩ := D (x := ⟨_, h11⟩) (y := ⟨_, h21⟩) (by simp [GridAdj])
  obtain ⟨c₂, hc₂⟩ := D (x := ⟨_, h21⟩) (y := ⟨_, h20⟩) (by simp [GridAdj])
  obtain ⟨d₂, hd₂⟩ := D (x := ⟨_, h20⟩) (y := ⟨_, h10⟩) (by simp [GridAdj])
  obtain ⟨hp₁, h00'⟩ := square_of_cycle ha hb₁ hc₁ hd₁ (inj (by simp)) (inj (by simp))
  obtain ⟨hp₂, h20'⟩ := square_of_cycle ha hb₂ hc₂ hd₂ (inj (by simp)) (inj (by simp))
  have hb₁₂ : b₁ ≠ b₂ := by
    rintro rfl
    exact inj (x := ⟨_, h00⟩) (y := ⟨_, h20⟩) (by simp) (h00'.trans h20'.symm)
  have hb₂' : b₂ = b₁ + 2 := by
    by_contra h
    exact opp_dirs a b₁ b₂ ⟨hp₁, hp₂, hb₁₂, h⟩
  subst hb₂'
  -- the sources around the middle edge
  set s := (φ ⟨_, h10⟩).1 with hsdef
  have hs : s ∈ S := (φ _).2
  have hs' : s + sc 4 (d4 a) ∈ S := by rw [← ha]; exact (φ _).2
  have ht₁ : s + sc 4 (d4 b₁) ∈ S := by rw [← h00']; exact (φ _).2
  have ht₁' : s + sc 4 (d4 a) + sc 4 (d4 b₁) ∈ S := by rw [← ha, ← hb₁]; exact (φ _).2
  have ht₂ : s + sc 4 (d4 (b₁ + 2)) ∈ S := by rw [← h20']; exact (φ _).2
  have ht₂' : s + sc 4 (d4 a) + sc 4 (d4 (b₁ + 2)) ∈ S := by rw [← ha, ← hb₂]; exact (φ _).2
  -- its connector
  have hadj : (gridGraph ladder).Adj ⟨_, h10⟩ ⟨_, h11⟩ := by
    show GridAdj ((1 : ℤ), (0 : ℤ)) (1, 1); simp [GridAdj]
  set K := (ψ ⟨s(⟨_, h10⟩, ⟨_, h11⟩), (SimpleGraph.mem_edgeSet _).2 hadj⟩).1 with hKdef
  have hK : K ∈ C := (ψ _).2
  obtain ⟨hm1, hm2⟩ := hφψ ⟨s(⟨_, h10⟩, ⟨_, h11⟩), (SimpleGraph.mem_edgeSet _).2 hadj⟩ _ _ rfl
  have hJ : Joins M K s (s + sc 4 (d4 a)) := by
    refine ⟨fun h => sc4d4_ne_zero a (add_left_cancel (h.symm.trans (add_zero s).symm)),
      hm1, ?_⟩
    rw [← ha]; exact hm2
  obtain ⟨p, p', hE, hE'⟩ := edge_contact hA hK hs hs' hJ
  -- the side of the connector
  obtain ⟨hAs, w, hw, hM⟩ := hA.module s hs
  have hE0 := hE
  obtain ⟨hqp, hcom, ⟨T₁, hT₁K, -, hp1⟩, ⟨T, hTM, hqT, hpT⟩⟩ := hE0
  have hpM : ModAt s p := by
    rw [← inRoom_module (hA.module _ hs)]; exact ((hcom p).2 (Or.inr rfl)).2
  rcases (hM T).1 hTM with hsT | ⟨k', rfl⟩
  · exact side_far a (close_of hsT hqT)
  have hk' : k' = a := side_wing a k' (close_of (by rw [← cNbr_eq]; exact (hw k').1) hqT)
  subst hk'
  have hcn : s + d4 k' ∈ (w k').verts := by rw [← cNbr_eq]; exact (hw k').1
  rcases side_point hp₁ (close_of hpT hcn) (close_of hpT hqT) hpM (fun h => hqp h.symm) with
    h | h | h
  · rw [h] at hp1; exact no_cnbr_in_conn hA hs hK hT₁K k' hp1
  · rw [h] at hE
    exact middle_side hA hs hp₁ hs' ht₁ ht₁' hK hJ hE hE'
  · rw [h] at hE
    exact middle_side hA hs (opp_perp k' b₁ hp₁) hs' ht₂ ht₂' hK hJ hE hE'

end Assembly
end UnilluminableRooms
