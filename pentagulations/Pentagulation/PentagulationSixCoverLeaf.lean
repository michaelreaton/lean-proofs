import Pentagulation.PentagulationSixCoverChanges
import Pentagulation.PentagulationSixCoverMiddle

/-!
# Leaf bounds at orders six, seven and eight

The two contributions of a port are kept separate. In particular, a
seven-interior leaf with a degree-two endpoint has at most thirteen
spokes. This is the improvement needed to bound the final profiles.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand Hand.Geo
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {d : D}

noncomputable def extra (K : Disk V D F) (d : D) :=
  ∑ x ∈ (K.boundaryVertices.erase (K.tail d)).erase (K.tail (K.reverse d)), (K.degree x - 4)

namespace Marked

omit [DecidableEq D] in
theorem charge (t : Marked K {d}) :
    K.interiorVertices.card + 2 = 2*K.surplus + K.degree (K.tail d) +
      K.degree (K.tail (K.reverse d)) + extra K d := by
  have hd := t.rim d (mem_singleton_self d)
  obtain ⟨hx, hy, hne⟩ := rimEdge_ends' (K := K) (x := K.tail d) (y := K.tail (K.reverse d))
    (Or.inl ⟨d,hd,rfl,rfl⟩)
  have hx' := (K.mem_boundaryVertices _).mpr hx
  have hy' := mem_erase.mpr ⟨hne.symm, (K.mem_boundaryVertices _).mpr hy⟩
  let M := (K.boundaryVertices.erase (K.tail d)).erase (K.tail (K.reverse d))
  have hM : M.card = K.boundaryLength - 2 := by
    simp [M, card_erase_of_mem hy',card_erase_of_mem hx',Nat.sub_sub]
  have hs : ∑ x ∈ M, K.degree x = 4 * M.card + extra K d := by
    calc
      _ = ∑ x ∈ M, (4 + (K.degree x - 4)) := by
        refine sum_congr rfl fun x h => ?_
        obtain ⟨hy, h'⟩ := mem_erase.mp h
        obtain ⟨hx, _⟩ := mem_erase.mp h'
        have : 4 ≤ K.degree x := by
          by_contra! hn
          obtain ⟨u, hu, he⟩ := t.low x (by omega)
          rw [mem_singleton] at hu
          subst u
          exact he.elim hx hy
        omega
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]; rfl
  have he := K.euler_interior_add_four_mul_boundary t.reg
  rw [← add_sum_erase _ _ hx', ← add_sum_erase _ _ hy', hs] at he
  have := t.len
  omega

omit [DecidableEq D] in
theorem spoke_count (t : Marked K {d}) (ch : Chordless K) :
    nS K d + 8 = 2*K.boundaryLength + K.degree (K.tail d) +
      K.degree (K.tail (K.reverse d)) + extra K d := by
  have hs : ∑ x ∈ K.boundaryVertices, K.degree x = nS K d + 2*K.boundaryLength := by
    rw [card_spokes_eq_sum (t.rim _ (mem_singleton_self _)), ← K.card_boundaryVertices,
      mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => by
      rw [inward_count, rim_degree t.len ch ((K.mem_boundaryVertices _).mp hx)]
  have he := K.euler_interior_add_four_mul_boundary t.reg
  have := t.charge
  omega

theorem spoke_bounds (t : Marked K {d}) (ch : Chordless K) (hj : K.interiorVertices.card ≤ 8) :
    (K.interiorVertices.card = 6 → nS K d ≤ 11) ∧
    nS K d + 12 ≤ 4*K.interiorVertices.card ∧
    (K.interiorVertices.card = 7 →
      (K.degree (K.tail d) = 2 ∨ K.degree (K.tail (K.reverse d)) = 2) → nS K d ≤ 13) := by
  have h₀ := t.rim d (mem_singleton_self d)
  let p := K.tail d
  let q := K.tail (K.reverse d)
  have he : RimEdge K p q := Or.inl ⟨d,h₀,rfl,rfl⟩
  have lo (u : V) (h : Low K u) : u = p ∨ u = q := by
    obtain ⟨e, hh, hk⟩ := t.low u h.2
    rw [mem_singleton] at hh; subst e; exact hk
  have impossible (u w : V) (hu : Low K u) (hw : Low K w) (hne : u ≠ w)
      (hr : ¬ RimEdge K u w) : False := by
    rcases lo _ hu with rfl | rfl <;> rcases lo _ hw with rfl | rfl
    · exact hne rfl
    · exact hr he
    · exact hr (rimEdge_symm K he)
    · exact hne rfl
  have h6 := t.small_leaf (by simp) ch
  obtain ⟨z,hz,hno⟩ : ∃ z, ¬ K.OnBoundary z ∧ ¬ HasRimNeighbour K z := by
    by_contra! hall
    obtain ⟨u,w,hu,hw,hn,hr⟩ := earLemma V D F K t.reg t.prop ch t.len
      (card_pos.mp (by omega)) hall
    exact impossible u w hu hw hn hr
  obtain ⟨x,hx,xp,xq⟩ := exists_boundary_ne K t.len p q
  have hg : 4 ≤ K.degree x := by
    by_contra! h
    exact (lo x ⟨hx, by omega⟩).elim xp xq
  obtain ⟨e, he'⟩ := exists_spoke ch hx (by omega)
  have hN := nS_pos h₀ he'
  let W := word t.reg h₀ hN
  have hz' : z ∈ W.interior := (K.mem_interiorVertices _).mpr hz
  have hl (i : ℕ) : W.L i ≠ z := by
    intro hi
    apply hno
    refine ⟨K.reverse (spk K d i), hi, ?_⟩
    rw [K.reverse_involutive]
    exact (spk_spec hN i).1.1
  have hm (i j) (hi : W.Mid i) (hh : W.Mid j) : W.L i = W.L j := by
    by_contra hn
    obtain ⟨u,w,hu,hw,he,hr⟩ := two_low_of_mids ch h₀ hN hi hh hn
    exact impossible u w hu hw he hr
  let X := ({p,q} : Finset V).filter fun x => K.degree x = 3
  have hX : W.midCount ≤ X.card := by
    unfold Word.SpokeWord.midCount
    apply card_le_card_of_injOn (fun i => K.tail (spk K d (i+1)))
    · intro i hi
      have hm' : MidAt K d i := (mem_filter.mp hi).2
      have hu := low_of_mid h₀ hN ch hm'
      apply mem_filter.mpr
      refine ⟨by rcases lo _ hu with h | h <;> simp [h], ?_⟩
      rw [rim_degree t.len ch hu.1, ← inward_count, card_spokesAt_mid h₀ hN hm']
    · intro i hi j hj he
      have eq := mid_alone h₀ hN (mem_filter.mp hi).2 (spk_spec hN (j+1)).1 he.symm
      exact succ_mod_inj hN (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) ((spk_eq_iff hN _ _).mp eq.symm)
  have h2 := hX.trans ((card_filter_le _ _).trans card_le_two)
  refine ⟨fun h => (Word.leaf_word_bound W z hz' hl h hm h2).2,
    Changes.coarse W hz' hl hj h2, fun h hlow => Changes.seven W hz' hl h (hX.trans ?_)⟩
  change K.degree p = 2 ∨ K.degree q = 2 at hlow
  apply card_le_one.mpr
  intro a ha b hb
  simp only [X,mem_filter,mem_insert,mem_singleton] at ha hb
  grind

/-- Uniform bounds for both leaves of a minimum map. -/
theorem leaf_sizes (t : Marked K {d}) (ch : Chordless K) (hj : K.interiorVertices.card ≤ 8) :
    (K.interiorVertices.card = 6 → K.boundaryLength ≤ 7 ∧
      (6 ≤ K.degree (K.tail d) + K.degree (K.tail (K.reverse d)) + extra K d →
       K.boundaryLength ≤ 6)) ∧
    (K.interiorVertices.card = 7 → K.boundaryLength ≤ 9 ∧
      (K.degree (K.tail d) = 2 ∨ K.degree (K.tail (K.reverse d)) = 2 →
       K.boundaryLength ≤ 8)) ∧
    (K.interiorVertices.card = 8 → K.boundaryLength ≤ 12 ∧
      (6 ≤ K.degree (K.tail d) + K.degree (K.tail (K.reverse d)) →
       K.boundaryLength ≤ 11)) := by
  obtain ⟨h6,hc,h7⟩ := t.spoke_bounds ch hj
  have := t.charge
  have := t.spoke_count ch
  have hd := t.rim d (mem_singleton_self d)
  have := rim_degree t.len ch (show K.OnBoundary (K.tail d) from ⟨d,rfl,hd⟩)
  have := rim_degree t.len ch (show K.OnBoundary (K.tail (K.reverse d)) from
    ⟨K.next d,K.facial_step _,(K.face_next _).trans hd⟩)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h6 h; omega
  · exact ⟨by omega, fun e => by have := h7 h e; omega⟩
  · omega

end Marked
end Pentagulation.Six.Cover
