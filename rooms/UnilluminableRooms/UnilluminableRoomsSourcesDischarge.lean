import UnilluminableRooms.UnilluminableRoomsSourcesIdentity

/-!
# Rooms with `n` sources: the credit is nonnegative

The only boundary A-points of negative credit are the *deficient* ones: credit `-2`, no full
spoke, two partial spokes on either side of a diagonal, both C-points in three tiles.  Each of
them has, across one of its two partial spokes, a boundary A-point `u` with credit at least
`2 r(u)` (`deficit_paid`).  Otherwise both feeders are sources or flat points of credit `0`, and
then either the B-point between them would be interior (it is a corner), or one or two tiles next
to it would form a hole, whose three or four sides would make up the whole boundary cycle
(`cycle_closed`).  Charging two units to such a `u` for each deficient neighbour proves
`∑ credit ≥ 0` (`credit_sum_nonneg`).
-/

namespace UnilluminableRooms
namespace Sources

open Finset

/-! ### Finite facts about fans and indices -/

theorem pat2_near : ∀ k₀ : Fin 8, k₀.val % 2 = 0 →
    nearK (pat2 k₀) k₀ = 1 ∧ nearK (pat2 k₀) (k₀ + 2) = 1 ∧ pat2 k₀ k₀ = true ∧
      pat2 k₀ (k₀ + 1) = true ∧
      ∀ k : Fin 8, k.val % 2 = 0 → nearK (pat2 k₀) k = 1 → k = k₀ ∨ k = k₀ + 2 := by
  decide

theorem pat4_full : ∀ k₀ k₁ : Fin 8, k₀.val % 2 = 0 → k₁.val % 2 = 0 → nearK (pat4 k₀) k₁ = 2 →
    k₁ = k₀ := by
  decide

theorem idx_even : ∀ k : Fin 8, k.val % 2 = 0 → (k - 2).val % 2 = 0 ∧ (k + 2).val % 2 = 0 ∧
    (k + 1).val % 2 = 1 ∧ k - 2 ≠ k + 2 := by
  decide

theorem pat4_near : ∀ k₁ : Fin 8, nearK (pat4 k₁) (k₁ - 2) = 1 ∧ nearK (pat4 k₁) (k₁ + 2) = 1 ∧
      pat4 k₁ (k₁ - 2) = true ∧ pat4 k₁ (k₁ + 2 - 1) = true ∧
      ∀ k : Fin 8, k.val % 2 = 0 → nearK (pat4 k₁) k = 1 → k = k₁ - 2 ∨ k = k₁ + 2 := by
  decide

theorem rS_pos {b : Fin 8 → Bool} {k : Fin 8} (hk : k.val % 2 = 0) (h : nearK b k = 2) :
    1 ≤ rS b := by
  unfold rS
  exact card_pos.2 ⟨k, by simp [hk, h]⟩

theorem nearK_all : nearK (fun _ => true) = fun _ => 2 := by decide

theorem both_of_card {s : Finset (Fin 8)} {x y : Fin 8} (hxy : x ≠ y) (hs : s ⊆ {x, y})
    (hc : s.card = 2) : x ∈ s ∧ y ∈ s := by
  have : s = {x, y} := eq_of_subset_of_card_le hs (by rw [card_pair hxy, hc])
  rw [this]; simp

theorem idx1 : ∀ k₀ : Fin 8, k₀ + 4 - 1 = k₀ + 3 ∧ k₀ + 6 - 1 = k₀ + 5 ∧ k₀ + 2 + 4 = k₀ + 6 ∧
    k₀ + 4 - 2 = k₀ + 2 ∧ k₀ + 6 + 2 = k₀ ∧ k₀ - 1 = k₀ + 7 ∧ k₀ + 2 + 4 = k₀ + 6 ∧
    k₀ + 5 - 1 = k₀ + 4 ∧ k₀ + 5 + 1 = k₀ + 6 ∧ k₀ + 4 + 1 = k₀ + 5 ∧ k₀ + 4 + 4 = k₀ ∧
    k₀ + 2 - 1 = k₀ + 1 := by
  decide

theorem idx_ne : ∀ k₀ : Fin 8, k₀.val % 2 = 0 → k₀ ≠ k₀ + 2 ∧ (k₀ + 4).val % 2 = 0 ∧
    (k₀ + 6).val % 2 = 0 ∧ (k₀ + 2).val % 2 = 0 := by
  decide

/-! ### Points around a deficient vertex -/

section Geometry

variable {a : Pt} (ha : IsAPoint a) {k₀ : Fin 8} (hk₀ : k₀.val % 2 = 0)
include ha hk₀

theorem geo_w1 : a + dir k₀ + dir k₀ + dir (k₀ + 2) + dir (k₀ + 2) =
    a + dir (k₀ + 1) + dir (k₀ + 1) := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> ext <;> simp [dir] <;> ring

theorem geo_w2 : a + dir (k₀ + 2) + dir (k₀ + 2) + dir k₀ + dir k₀ =
    a + dir (k₀ + 1) + dir (k₀ + 1) := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> ext <;> simp [dir] <;> ring

theorem geo_o5 : a + dir (k₀ + 1) + dir (k₀ + 1) + oA (k₀ + 5) = a + dir k₀ + dir k₀ ∧
    oS (k₀ + 5) = k₀ + 2 := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> refine ⟨?_, by decide⟩ <;> ext <;> simp [dir, oA] <;> ring

theorem geo_o4 : a + dir (k₀ + 1) + dir (k₀ + 1) + oA (k₀ + 4) = a + dir (k₀ + 2) + dir (k₀ + 2) ∧
    oS (k₀ + 4) = k₀ + 7 := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> refine ⟨?_, by decide⟩ <;> ext <;> simp [dir, oA] <;> ring

theorem geo_beta : a + dir (k₀ + 1) + dir (k₀ + 1) + dir (k₀ + 5) = a + dir (k₀ + 1) := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> ext <;> simp [dir] <;> ring

/-- The point `a` is none of the four points around the B-point `a + dir (k₀ + 1)`. -/
theorem geo_far : a ≠ a + dir (k₀ + 1) + dir (k₀ + 1) ∧ a ≠ a + dir (k₀ + 1) ∧
    a ≠ a + dir (k₀ + 1) + dir (k₀ + 1) + dir (k₀ + 6) ∧
    a ≠ a + dir (k₀ + 1) + dir (k₀ + 1) + dir (k₀ + 4) := by
  obtain ⟨x, y⟩ := a
  fin_cases k₀ <;> simp at hk₀ <;> simp [dir] <;> omega

theorem geo_ne : dir (k₀ + 5) ≠ dir (k₀ + 6) ∧ dir (k₀ + 4) ≠ dir (k₀ + 6) ∧
    dir (k₀ + 4) ≠ dir (k₀ + 5) := by
  fin_cases k₀ <;> simp at hk₀ <;> decide

theorem mem_B' (t : Tile) (h : a + dir (k₀ + 1) ∈ t.verts) :
    t = tileA a k₀ ∨ t = tileA a (k₀ + 1) ∨
      t = tileA (a + dir k₀ + dir k₀) (k₀ + 2) ∨ t = tileA (a + dir k₀ + dir k₀) (k₀ + 3) ∨
      t = tileA (a + dir (k₀ + 1) + dir (k₀ + 1)) (k₀ + 4) ∨
      t = tileA (a + dir (k₀ + 1) + dir (k₀ + 1)) (k₀ + 5) ∨
      t = tileA (a + dir (k₀ + 2) + dir (k₀ + 2)) (k₀ + 6) ∨
      t = tileA (a + dir (k₀ + 2) + dir (k₀ + 2)) (k₀ + 7) := by
  have := mem_B ha (k₀ + 1) (idx_even k₀ hk₀).2.2.1 t h
  have e : ∀ k₀ : Fin 8, k₀ + 1 - 1 = k₀ ∧ k₀ + 1 + 1 = k₀ + 2 ∧ k₀ + 1 + 2 = k₀ + 3 ∧
      k₀ + 1 + 3 = k₀ + 4 ∧ k₀ + 1 + 4 = k₀ + 5 ∧ k₀ + 1 + 5 = k₀ + 6 ∧ k₀ + 1 + 6 = k₀ + 7 := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e k₀
  rwa [e1, e2, e3, e4, e5, e6, e7] at this

end Geometry

/-! ### The cycle cannot close around a small hole -/

section Room

variable {R : Finset Tile} {L : ℕ} {v : Fin (L + 3) → Pt}

/-- If every point of `S` has two boundary neighbours in `S`, the boundary cycle lies in `S`. -/
theorem cycle_closed (hc : IsBdryCycle R v) (S : Finset Pt)
    (hS : ∀ p ∈ S, ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧ IsBdryEdge R p q₁ ∧ IsBdryEdge R p q₂)
    (hne : S.Nonempty) : ∀ j, v j ∈ S := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q₁, _, q₂, _, _, h1, _⟩ := hS p hp
  obtain ⟨j₀, rfl⟩ := on_cycle_of_bdry hc h1
  have step : ∀ j, v j ∈ S → v (j + 1) ∈ S := by
    intro j hj
    obtain ⟨q₁, hq₁, q₂, hq₂, hne, e1, e2⟩ := hS (v j) hj
    rcases (hc.nbrs j q₁).1 e1 with r1 | r1 <;> rcases (hc.nbrs j q₂).1 e2 with r2 | r2
    · exact r1 ▸ hq₁
    · exact r1 ▸ hq₁
    · exact r2 ▸ hq₂
    · exact absurd (r1.trans r2.symm) hne
  have hall : ∀ d : Fin (L + 3), v (j₀ + d) ∈ S := by
    intro d
    induction d using Fin.induction with
    | zero => simpa using hp
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact step _ ih
  intro j
  have := hall (j - j₀)
  rwa [add_sub_cancel] at this

/-- Local analysis at a boundary A-point. -/
theorem local_credit (hc : IsBdryCycle R v) {a : Pt} (haK : a ∈ KA R) :
    (credit R a = -2 ∧ rS (fb R a) = 0 ∧ lS (fb R a) = 2 ∧ dS R a = 2) ∨
    (credit R a < 2 * rS (fb R a) ∧ rS (fb R a) = 1 ∧ lS (fb R a) = 2 ∧ dS R a = 2 ∧
      flatB (fb R a) = true) ∨
    2 * (rS (fb R a) : ℤ) ≤ credit R a := by
  rw [KA_eq hc, mem_image] at haK
  obtain ⟨j, hjA, rfl⟩ := haK
  have hA : IsAPoint (v j) := (mem_filter.1 hjA).2
  obtain ⟨hl, hflat⟩ := fan_facts _ (tcnt_two hc hA)
  have hf : flatN R (v j) = if 2 * rS (fb R (v j)) + lS (fb R (v j)) = 4 then 1 else 0 := by
    unfold flatN
    by_cases h : flatB (fb R (v j)) = true
    · rw [if_pos h, if_pos (hflat.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hflat.2 h'))]
  have := credit_cases _ _ _ _ hl (dS_le R (v j)) hf
  unfold credit
  rcases this with h | ⟨h1, h2, h3, h4, h5⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, hflat.2 h5⟩)
  · exact Or.inr (Or.inr h)

theorem fb_eq_of {R : Finset Tile} {a : Pt} {b : Fin 8 → Bool} (h : ∀ k, fb R a k = b k) :
    fb R a = b := funext h

theorem mem_of_fb {R : Finset Tile} {a : Pt} {k : Fin 8} (h : fb R a k = true) :
    tileA a k ∈ R := by
  simpa [fb] using h

/-- A feeder that is not a good payer: a source, or a flat point of credit `0` whose full spoke
is `k₁`.  Across the spoke `m = k₁ ± 2` it has the tile next to the full spoke, and the C-point
there lies in three tiles. -/
theorem bad_feeder (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) {u : Pt} (huA : u ∈ Aset R)
    {k₁ : Fin 8} (hk₁ : k₁.val % 2 = 0) (hfull : nearK (fb R u) k₁ = 2)
    (hbad : ¬ (u ∈ KA R ∧ 2 * (rS (fb R u) : ℤ) ≤ credit R u)) (m : Fin 8)
    (hm : m = k₁ - 2 ∨ m = k₁ + 2) :
    (m = k₁ - 2 → tileA u m ∈ R) ∧ (m = k₁ + 2 → tileA u (m - 1) ∈ R) ∧
      (nearK (fb R (u + dir m + dir m)) (m + 4) = 2 ∨
        (u ∈ Src R ∧ nearK (fb R (u + dir m + dir m)) (m + 4) = 1)) := by
  have hu : IsAPoint u := (mem_filter.1 huA).2
  have hm2 : m.val % 2 = 0 := by
    rcases hm with rfl | rfl
    · exact (idx_even k₁ hk₁).1
    · exact (idx_even k₁ hk₁).2.1
  have htc := tcount_C R hu hm2
  by_cases hsrc : ∀ k, tileA u k ∈ R
  · have hall : fb R u = fun _ => true := funext fun k => by simp [fb, hsrc k]
    have hsrc' : u ∈ Src R := mem_filter.2 ⟨huA, hsrc⟩
    refine ⟨fun _ => hsrc m, fun _ => hsrc (m - 1), Or.inr ⟨hsrc', ?_⟩⟩
    have hn : nearK (fb R u) m = 2 := by rw [hall, nearK_all]
    have hcs := mem_Cset_of_near hu hm2 (by omega : 1 ≤ nearK (fb R u) m)
    rcases Cset_tcount hP hcs with h | h <;> omega
  · have huK : u ∈ KA R := mem_filter.2 ⟨huA, hsrc⟩
    have hlt : ¬ 2 * (rS (fb R u) : ℤ) ≤ credit R u := fun h => hbad ⟨huK, h⟩
    have hr1 := rS_pos hk₁ hfull
    rcases local_credit hc huK with ⟨_, h0, _⟩ | ⟨_, hr, hl, hd, hfl⟩ | h
    · omega
    · rw [KA_eq hc, mem_image] at huK
      obtain ⟨j, hjA, hj⟩ := huK
      have hA : IsAPoint (v j) := (mem_filter.1 hjA).2
      have ht2 := tcnt_two hc hA
      rw [hj] at ht2
      obtain ⟨k₂, hk₂, hpat⟩ := fan_zero _ ht2 hr hl hfl
      have hfb := fb_eq_of hpat
      rw [hfb] at hfull
      have e := pat4_full k₂ k₁ hk₂ hk₁ hfull
      subst e
      obtain ⟨n1, n2, p1, p2, hsub⟩ := pat4_near k₁
      -- both partial spokes have their C-point in three tiles
      have hdS : (univ.filter fun k : Fin 8 => k.val % 2 = 0 ∧ nearK (fb R u) k = 1 ∧
          tcount R (u + dir k) = 3) ⊆ {k₁ - 2, k₁ + 2} := by
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        rw [hfb] at hk
        simpa using hsub k hk.1 hk.2.1
      have hne : k₁ - 2 ≠ k₁ + 2 := (idx_even k₁ hk₁).2.2.2
      obtain ⟨b1, b2⟩ := both_of_card hne hdS hd
      have h3 : tcount R (u + dir m) = 3 := by
        rcases hm with rfl | rfl
        · exact (mem_filter.1 b1).2.2.2
        · exact (mem_filter.1 b2).2.2.2
      have hnm : nearK (fb R u) m = 1 := by
        rw [hfb]; rcases hm with rfl | rfl
        · exact n1
        · exact n2
      refine ⟨fun e => mem_of_fb (by rw [hfb, e]; exact p1),
        fun e => mem_of_fb (by rw [hfb, e]; exact p2), Or.inl (by omega)⟩
    · exact absurd h hlt

/-- **Every deficient vertex has a good payer.** -/
theorem deficit_paid (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) {a : Pt} (haK : a ∈ KA R)
    (hneg : credit R a < 0) :
    ∃ u ∈ KA R, 2 * (rS (fb R u) : ℤ) ≤ credit R u ∧
      ∃ k : Fin 8, k.val % 2 = 0 ∧ nearK (fb R u) k = 2 ∧ u + dir k + dir k = a := by
  have ha : IsAPoint a := (mem_filter.1 (mem_filter.1 haK).1).2
  obtain ⟨_, hr, hl, hd⟩ : credit R a = -2 ∧ rS (fb R a) = 0 ∧ lS (fb R a) = 2 ∧ dS R a = 2 := by
    rcases local_credit hc haK with h | ⟨h1, h2, h3, h4, _⟩ | h
    · exact h
    · unfold credit flatN at h1 hneg; split_ifs at hneg <;> omega
    · omega
  -- the fan of `a`
  have haK' := haK
  rw [KA_eq hc, mem_image] at haK'
  obtain ⟨j₀, hjA, hj₀⟩ := haK'
  have ht2 := tcnt_two hc (hj₀ ▸ ha)
  rw [hj₀] at ht2
  obtain ⟨k₀, hk₀, hpat⟩ := fan_deficit _ ht2 hr hl
  have hfb := fb_eq_of hpat
  obtain ⟨n0, n2, p0, p1, hsub⟩ := pat2_near k₀ hk₀
  obtain ⟨hne02, hk4, hk6, hk2⟩ := idx_ne k₀ hk₀
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := idx1 k₀
  -- both partial spokes have their C-point in three tiles
  have hdS : (univ.filter fun k : Fin 8 => k.val % 2 = 0 ∧ nearK (fb R a) k = 1 ∧
      tcount R (a + dir k) = 3) ⊆ {k₀, k₀ + 2} := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [hfb] at hk
    simpa using hsub k hk.1 hk.2.1
  obtain ⟨b0, b2⟩ := both_of_card hne02 hdS hd
  have t0 : tcount R (a + dir k₀) = 3 := (mem_filter.1 b0).2.2.2
  have t2 : tcount R (a + dir (k₀ + 2)) = 3 := (mem_filter.1 b2).2.2.2
  -- the two feeders
  have c0 := tcount_C R ha hk₀
  have c2 := tcount_C R ha hk2
  rw [hfb, n0] at c0
  rw [hfb, n2, i3] at c2
  have f1 : nearK (fb R (a + dir k₀ + dir k₀)) (k₀ + 4) = 2 := by omega
  have f2 : nearK (fb R (a + dir (k₀ + 2) + dir (k₀ + 2))) (k₀ + 6) = 2 := by omega
  have hu₁A : a + dir k₀ + dir k₀ ∈ Aset R :=
    mem_Aset_of_near (isA_add_dir_dir ha k₀) (k := k₀ + 4) (by omega)
  have hu₂A : a + dir (k₀ + 2) + dir (k₀ + 2) ∈ Aset R :=
    mem_Aset_of_near (isA_add_dir_dir ha (k₀ + 2)) (k := k₀ + 6) (by omega)
  set u₁ := a + dir k₀ + dir k₀ with hu₁
  set u₂ := a + dir (k₀ + 2) + dir (k₀ + 2) with hu₂
  set w := a + dir (k₀ + 1) + dir (k₀ + 1) with hw
  by_contra hno
  have bad : ∀ u, ∀ k : Fin 8, k.val % 2 = 0 → nearK (fb R u) k = 2 → u + dir k + dir k = a →
      ¬ (u ∈ KA R ∧ 2 * (rS (fb R u) : ℤ) ≤ credit R u) :=
    fun u k hk hn he hgood => hno ⟨u, hgood.1, hgood.2, k, hk, hn, he⟩
  have back1 : u₁ + dir (k₀ + 4) + dir (k₀ + 4) = a := far_far a k₀
  have back2 : u₂ + dir (k₀ + 6) + dir (k₀ + 6) = a := by
    rw [hu₂, ← i3]; exact far_far a (k₀ + 2)
  obtain ⟨g1, -, h1⟩ := bad_feeder hc hP hu₁A hk4 f1 (bad u₁ _ hk4 f1 back1) (k₀ + 2)
    (Or.inl i4.symm)
  obtain ⟨-, g2, h2⟩ := bad_feeder hc hP hu₂A hk6 f2 (bad u₂ _ hk6 f2 back2) k₀
    (Or.inr i5.symm)
  have U1 : tileA u₁ (k₀ + 2) ∈ R := g1 i4.symm
  have U2 : tileA u₂ (k₀ + 7) ∈ R := by rw [← i6]; exact g2 i5.symm
  rw [geo_w1 ha hk₀, show k₀ + 2 + 4 = k₀ + 6 from i3] at h1
  rw [geo_w2 ha hk₀, show k₀ + 4 = k₀ + 4 from rfl] at h2
  -- tiles of `w` along its two spokes towards the B-point
  have hw6 : nearK (fb R w) (k₀ + 6) = (fb R w (k₀ + 5)).toNat + (fb R w (k₀ + 6)).toNat := by
    unfold nearK; rw [i2]
  have hw4 : nearK (fb R w) (k₀ + 4) = (fb R w (k₀ + 3)).toNat + (fb R w (k₀ + 4)).toNat := by
    unfold nearK; rw [i1]
  have A0 : tileA a k₀ ∈ R := mem_of_fb (by rw [hfb]; exact p0)
  have A1 : tileA a (k₀ + 1) ∈ R := mem_of_fb (by rw [hfb]; exact p1)
  have U1' : tileA u₁ (k₀ + 3) ∈ R := by
    have : nearK (fb R u₁) (k₀ + 4) = 2 := f1
    unfold nearK at this; rw [i1] at this
    apply mem_of_fb; revert this
    cases fb R u₁ (k₀ + 3) <;> cases fb R u₁ (k₀ + 4) <;> simp
  have U2' : tileA u₂ (k₀ + 6) ∈ R := by
    have : nearK (fb R u₂) (k₀ + 6) = 2 := f2
    unfold nearK at this
    apply mem_of_fb; revert this
    cases fb R u₂ (k₀ + 6) <;> cases fb R u₂ (k₀ + 6 - 1) <;> simp
  -- the B-point `β` between the four A-points is a corner, hence not interior
  set β := a + dir (k₀ + 1) with hβ
  have hβB : IsBPoint β := isB_add_dir ha (idx_even k₀ hk₀).2.2.1
  have hβin : InRoom R β := ⟨_, A0, (mem_tileA ha _ _).2 (Or.inr (Or.inr rfl))⟩
  have hβint : ¬ IsInteriorPt R β := by
    obtain ⟨j, hj⟩ := on_cycle_of_corner hc (corner_of_room hP (B_not_A hβB) hβin)
    rw [← hj]; exact hc.not_interior j
  have hw : IsAPoint w := isA_add_dir_dir ha (k₀ + 1)
  have hβw : w + dir (k₀ + 5) = β := geo_beta ha hk₀
  -- the hole lemma
  have hole : ∀ S : Finset Pt, a ∉ S → S.Nonempty →
      (∀ p ∈ S, ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧ IsBdryEdge R p q₁ ∧ IsBdryEdge R p q₂) → False := by
    intro S haS hne hS
    exact haS (hj₀ ▸ cycle_closed hc S hS hne j₀)
  obtain ⟨d1, d2, d3, d4⟩ := geo_far ha hk₀
  obtain ⟨e56, e46, e45⟩ := geo_ne ha hk₀
  set c₃ := w + dir (k₀ + 6) with hc₃
  set c₄ := w + dir (k₀ + 4) with hc₄
  have ne_wβ : w ≠ β := by
    rw [← hβw]; intro e; exact dir_ne_zero _ (by simpa using congrArg (· - w) e.symm)
  have ne_wc3 : w ≠ c₃ := by
    intro e; apply dir_ne_zero (k₀ + 6); rw [hc₃] at e; simpa using congrArg (· - w) e.symm
  have ne_wc4 : w ≠ c₄ := by
    intro e; apply dir_ne_zero (k₀ + 4); rw [hc₄] at e; simpa using congrArg (· - w) e.symm
  have ne_βc3 : β ≠ c₃ := by rw [← hβw]; intro e; exact e56 (add_left_cancel e)
  have ne_βc4 : β ≠ c₄ := by rw [← hβw]; intro e; exact e45 (add_left_cancel e).symm
  have ne_c3c4 : c₃ ≠ c₄ := by intro e; exact e46 (add_left_cancel e).symm
  -- boundary edges around the hole, in terms of tiles
  have Ewβ : IsBdryEdge R w β ↔ (tileA w (k₀ + 4) ∈ R ↔ tileA w (k₀ + 5) ∉ R) := by
    rw [← hβw, bdry_radial R hw, i8]
  have Ewc3 : IsBdryEdge R w c₃ ↔ (tileA w (k₀ + 5) ∈ R ↔ tileA w (k₀ + 6) ∉ R) := by
    rw [hc₃, bdry_radial R hw, i2]
  have Ewc4 : IsBdryEdge R w c₄ ↔ (tileA w (k₀ + 3) ∈ R ↔ tileA w (k₀ + 4) ∉ R) := by
    rw [hc₄, bdry_radial R hw, i1]
  have Eβc3 : IsBdryEdge R β c₃ ↔ (tileA w (k₀ + 5) ∈ R ↔ tileA u₁ (k₀ + 2) ∉ R) := by
    have := bdry_outer R hw (k₀ + 5)
    rw [i9, (geo_o5 ha hk₀).1, (geo_o5 ha hk₀).2, hβw] at this
    exact this
  have Ec4β : IsBdryEdge R c₄ β ↔ (tileA w (k₀ + 4) ∈ R ↔ tileA u₂ (k₀ + 7) ∉ R) := by
    have := bdry_outer R hw (k₀ + 4)
    rw [i10, (geo_o4 ha hk₀).1, (geo_o4 ha hk₀).2, hβw] at this
    exact this
  have fbw : ∀ k, fb R w k = decide (tileA w k ∈ R) := fun k => rfl
  by_cases W5 : tileA w (k₀ + 5) ∈ R <;> by_cases W4 : tileA w (k₀ + 4) ∈ R
  · -- `β` would be interior
    apply hβint
    intro t ht
    rcases mem_B' ha hk₀ t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- one missing tile `w, c₄, β`
    have W3 : tileA w (k₀ + 3) ∈ R := by
      rcases h2 with h | ⟨_, h⟩ <;> rw [hw4, fbw, fbw] at h <;> simp [W4] at h <;> revert h <;>
        by_cases q : tileA w (k₀ + 3) ∈ R <;> simp [q]
    have b1 := Ewβ.2 (by simp [W4, W5])
    have b2 := Ewc4.2 (by simp [W3, W4])
    have b3 := Ec4β.2 (by simp [W4, U2])
    refine hole {w, c₄, β}
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1, d4, d2⟩) (by simp) ?_
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨c₄, by simp, β, by simp, ne_βc4.symm, b2, b1⟩
    · exact ⟨w, by simp, β, by simp, ne_wβ, b2.symm, b3⟩
    · exact ⟨w, by simp, c₄, by simp, ne_wc4, b1.symm, b3.symm⟩
  · -- `W5` missing, `W4` present: one missing tile `w, β, c₃`
    have W6 : tileA w (k₀ + 6) ∈ R := by
      rcases h1 with h | ⟨_, h⟩ <;> rw [hw6, fbw, fbw] at h <;> simp [W5] at h <;> revert h <;>
        by_cases q : tileA w (k₀ + 6) ∈ R <;> simp [q]
    have b1 := Ewβ.2 (by simp [W4, W5])
    have b2 := Ewc3.2 (by simp [W5, W6])
    have b3 := Eβc3.2 (by simp [W5, U1])
    refine hole {w, β, c₃}
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1, d2, d3⟩) (by simp) ?_
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨β, by simp, c₃, by simp, ne_βc3, b1, b2⟩
    · exact ⟨w, by simp, c₃, by simp, ne_wc3, b1.symm, b3⟩
    · exact ⟨w, by simp, β, by simp, ne_wβ, b2.symm, b3.symm⟩
  · -- two missing tiles: the hole `w, c₃, β, c₄`
    have W6 : tileA w (k₀ + 6) ∈ R := by
      rcases h1 with h | ⟨_, h⟩ <;> rw [hw6, fbw, fbw] at h <;> simp [W5] at h <;> revert h <;>
        by_cases q : tileA w (k₀ + 6) ∈ R <;> simp [q]
    have W3 : tileA w (k₀ + 3) ∈ R := by
      rcases h2 with h | ⟨_, h⟩ <;> rw [hw4, fbw, fbw] at h <;> simp [W4] at h <;> revert h <;>
        by_cases q : tileA w (k₀ + 3) ∈ R <;> simp [q]
    have b1 := Ewc3.2 (by simp [W5, W6])
    have b2 := Ewc4.2 (by simp [W3, W4])
    have b3 := Eβc3.2 (by simp [W5, U1])
    have b4 := Ec4β.2 (by simp [W4, U2])
    refine hole {w, c₃, β, c₄}
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1, d3, d2, d4⟩) (by simp) ?_
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨c₃, by simp, c₄, by simp, ne_c3c4, b1, b2⟩
    · exact ⟨w, by simp, β, by simp, ne_wβ, b1.symm, b3.symm⟩
    · exact ⟨c₃, by simp, c₄, by simp, ne_c3c4, b3, b4.symm⟩
    · exact ⟨w, by simp, β, by simp, ne_wβ, b2.symm, b4⟩

/-- **The credit is nonnegative.** -/
theorem credit_sum_nonneg (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) :
    0 ≤ ∑ a ∈ KA R, credit R a := by
  set D := (KA R).filter fun a => credit R a < 0 with hD
  set G := (KA R).filter fun a => 2 * (rS (fb R a) : ℤ) ≤ credit R a with hG
  set F := (G ×ˢ (univ : Finset (Fin 8))).filter
    (fun x => x.2.val % 2 = 0 ∧ nearK (fb R x.1) x.2 = 2) with hF
  have hDm : ∀ a ∈ D, credit R a = -2 := by
    intro a ha
    obtain ⟨haK, hneg⟩ := mem_filter.1 ha
    rcases local_credit hc haK with h | ⟨h1, h2, h3, h4, _⟩ | h
    · exact h.1
    · unfold credit flatN at h1 hneg ⊢; split_ifs at hneg ⊢; omega
    · omega
  have hsumD : ∑ a ∈ D, credit R a = -2 * D.card := by
    rw [sum_congr rfl hDm, sum_const, nsmul_eq_mul]; ring
  have hsub : D ⊆ F.image (fun x => x.1 + dir x.2 + dir x.2) := by
    intro a ha
    obtain ⟨haK, hneg⟩ := mem_filter.1 ha
    obtain ⟨u, huK, hgood, k, hk, hn, he⟩ := deficit_paid hc hP haK hneg
    exact mem_image.2 ⟨(u, k), mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨huK, hgood⟩,
      mem_univ _⟩, hk, hn⟩, he⟩
  have hDF : D.card ≤ F.card := (card_le_card hsub).trans card_image_le
  have hGF : ∑ a ∈ G, rS (fb R a) = F.card := by
    unfold rS; rw [sum_flags]
  have hGsub : G ⊆ (KA R).filter fun a => ¬ credit R a < 0 := by
    intro a ha
    obtain ⟨haK, h⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨haK, by push Not; exact le_trans (by positivity) h⟩
  have hnn : ∑ a ∈ G, credit R a ≤ ∑ a ∈ (KA R).filter (fun a => ¬ credit R a < 0), credit R a := by
    apply sum_le_sum_of_subset_of_nonneg hGsub
    intro a ha _
    exact le_of_not_gt (mem_filter.1 ha).2
  have hG2 : ∑ a ∈ G, 2 * (rS (fb R a) : ℤ) ≤ ∑ a ∈ G, credit R a :=
    sum_le_sum fun a ha => (mem_filter.1 ha).2
  rw [← mul_sum] at hG2
  have hcast : (∑ a ∈ G, (rS (fb R a) : ℤ)) = F.card := by exact_mod_cast hGF
  rw [← sum_filter_add_sum_filter_not (KA R) (fun a => credit R a < 0), ← hD, hsumD]
  have : (D.card : ℤ) ≤ F.card := by exact_mod_cast hDF
  linarith

end Room

end Sources
end UnilluminableRooms
