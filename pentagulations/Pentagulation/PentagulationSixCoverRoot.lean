import Pentagulation.PentagulationSixCoverRoster
import Pentagulation.PentagulationSixCoverProfiles

/-!
# Read a leaf from the dropped endpoint and reject all other words
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

theorem mem_tails (l : List ℕ) (h : ℕ) (lo : ∀ x ∈ l, 4 ≤ x)
    (hs : l.sum = 4*l.length+h) : l.map (2*·) ∈ tails l.length h := by
  induction l generalizing h with
  | nil =>
    simp at hs
    subst h; simp [tails]
  | cons x l ih =>
    have hx := lo x (by simp)
    have hl : ∀ y ∈ l, 4 ≤ y := fun y hy => lo y (by simp [hy])
    have hb : 4*l.length ≤ l.sum := by
      have := List.sum_le_sum (l := l) (f := fun _ => 4) (g := id) hl
      simpa [mul_comm] using this
    simp only [List.length_cons,List.sum_cons] at hs
    rw [List.length_cons, tails]
    exact List.mem_flatMap.mpr ⟨x-4,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨_,ih (h-(x-4)) hl (by omega), by simp [Nat.add_sub_of_le hx]⟩⟩

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {d : D} {i : Bool}

noncomputable def bare (K : Disk V D F) (d : D) : LowerProfiles.Profile :=
  ⟨K.boundaryWord (fun _ => false) d,K.surplus⟩

omit [DecidableEq D] in
theorem Marked.rims (t : Marked K {d}) {m : ℕ} (hm : K.boundaryLength ≤ m+2) :
    (bare K d).rim ∈ rims (K.degree (K.tail d)) (K.degree (K.tail (K.reverse d)))
      (extra K d) m := by
  let g := fun k : ℕ => K.degree (K.tail ((K.next^[k]) d))
  let l := ((List.range K.boundaryLength).drop 2).map g
  have hd := t.rim _ (mem_singleton_self _)
  have hl := t.len
  have len : l.length + 2 = K.boundaryLength := by simp [l]; omega
  have lo : ∀ x ∈ l, 4 ≤ x := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hk
    rw [List.getElem_drop,List.getElem_range] at eq
    rw [List.length_drop,List.length_range] at hi
    subst k
    apply t.high
    intro he
    obtain ⟨e,he,hx⟩ := mem_ends.mp he
    rw [mem_singleton] at he
    subst e
    have hi' := K.boundary_tail_inj d hd (a₁ := ⟨2+i,by omega⟩)
    rcases hx with hx | hx
    · have := congrArg Fin.val (hi' (a₂ := ⟨0,by omega⟩) hx)
      simp at this
    · have := congrArg Fin.val (hi' (a₂ := ⟨1,by omega⟩) (hx.trans (K.facial_step d).symm))
      simp at this; omega
  have eq : (bare K d).rim = 2*K.degree (K.tail d) :: 2*K.degree (K.tail (K.reverse d)) ::
      l.map (2*·) := by
    change K.boundaryWord (fun _ => false) d = _
    unfold boundaryWord
    rw [← List.take_append_drop 2 (List.range K.boundaryLength),List.map_append,
      List.take_range, min_eq_left (show 2 ≤ K.boundaryLength by omega)]
    simp [l, g, show List.range 2 = [0,1] by decide,Function.comp_def,K.facial_step]
  have hs := K.sum_word_map_degree (fun _ => false) d hd id
  change ((bare K d).rim.map _).sum = _ at hs
  rw [eq] at hs
  simp [Function.comp_def] at hs
  have := K.euler_interior_add_four_mul_boundary t.reg
  have := t.charge
  have he := mem_tails l (extra K d) lo (by omega)
  rw [eq]
  refine List.mem_flatMap.mpr ⟨l.length-1,List.mem_range.mpr (by omega),?_⟩
  rw [show l.length - 1 + 1 = l.length by omega]
  exact List.mem_map.mpr ⟨_,he,rfl⟩

omit [DecidableEq D] in
theorem Marked.classify (t : Marked K {d}) {m : ℕ} (hm : K.boundaryLength ≤ m+2)
    (hv : Fintype.card V ≤ 15)
    (hc : checkRow (K.degree (K.tail d)) (K.degree (K.tail (K.reverse d))) (extra K d) m
      K.surplus = true) : bare K d = c3 ∨ bare K d = c4 ∨ bare K d = c5 := by
  have h : allowed (bare K d) = true := List.all_eq_true.mp hc _ (t.rims hm)
  have acc := K.search_normalize_of_peelingSound
    (peelingSound_of_inducedDartBound inducedDartBound) (fun _ => false) d
    (t.rim d (by simp)) t.reg t.prop (by simp [TagSafe]) 16 (by omega)
  change LowerProfiles.search 16 (bare K d).normalize = true at acc
  simpa only [allowed,acc,Bool.not_true,Bool.or_false,Bool.or_eq_true,beq_iff_eq,or_assoc] using h

omit [DecidableEq D] in
theorem Marked.mirror (t : Marked K {d}) : Marked K.mirror {K.reverse d} := by
  refine ⟨K.mirror_regular t.reg, K.mirror_proper t.prop, K.mirror_boundaryLength.symm ▸ t.len,
    ?_,?_⟩
  · intro e he
    rw [mem_singleton] at he
    subst e
    change K.face (K.reverse (K.reverse d)) = none
    rw [K.reverse_involutive]
    exact t.rim d (by simp)
  · intro x hx
    obtain ⟨u,hu,he⟩ := t.low x hx
    rw [mem_singleton] at hu
    subst u
    refine ⟨K.reverse d,by simp,?_⟩
    change x = K.tail (K.reverse d) ∨ x = K.tail (K.reverse (K.reverse d))
    rw [K.reverse_involutive]
    exact he.symm

def orient (K : Disk V D F) (i : Bool) := if i then K.mirror else K
def port (K : Disk V D F) (d : D) (i : Bool) := if i then K.reverse d else d

omit [DecidableEq D] in
theorem Marked.orient (t : Marked K {d}) (i : Bool) :
    Marked (Cover.orient K i) {port K d i} := by
  cases i
  · exact t
  · exact t.mirror

omit [DecidableEq D] in
theorem Profile.classify (r : Profile K d i) :
    let w := bare (orient K i) (port K d i)
    w = c3 ∨ w = c4 ∨ w = c5 := by
  have hl : (orient K i).boundaryLength = K.boundaryLength := by
    cases i
    · rfl
    · exact K.mirror_boundaryLength
  have he : (orient K i).surplus = K.surplus := by
    cases i
    · rfl
    · exact K.mirror_surplus
  have hp : (orient K i).degree ((orient K i).tail (port K d i)) = valence K d i := by
    cases i <;> rfl
  have hq : (orient K i).degree ((orient K i).tail ((orient K i).reverse (port K d i))) =
      valence K d (!i) := by
    cases i
    · rfl
    · change K.degree (K.tail (K.reverse (K.reverse d))) = K.degree (K.tail d)
      rw [K.reverse_involutive]
  have t := r.leaf.marked.orient i
  have hu : extra (orient K i) (port K d i) = extra K d := by
    have h := t.charge
    rw [he,hp,hq] at h
    have := r.leaf.charge i
    have h₁ := K.card_interior_add_boundary
    have h₂ := (orient K i).card_interior_add_boundary
    omega
  have h₁ := K.card_interior_add_boundary
  have hv : Fintype.card V ≤ 15 := by
    have := r.six
    have := r.seven
    have := r.row
    unfold Row Rows at this
    omega
  have rr := r.row
  unfold Row Rows at rr
  rcases rr with ⟨h,a,b,c,e⟩ | ⟨h,a,b,c,e⟩ | ⟨h,a,b,c,e⟩ | ⟨h,a,b,c,e⟩
  · apply t.classify (m := 4) (by rw [hl]; exact r.six h) hv
    rw [he,hp,hq,hu,a,b,c,e]; exact row33
  · apply t.classify (m := 4) (by rw [hl]; exact r.six h) hv
    rw [he,hp,hq,hu,a,b,c,e]; exact row42
  · apply t.classify (m := 4) (by rw [hl]; exact r.six h) hv
    rw [he,hp,hq,hu,a,b,c,e]; exact row32
  · apply t.classify (m := 6) (by rw [hl]; exact r.seven h) hv
    rw [he,hp,hq,hu,a,b,c,e]; exact row7

end Pentagulation.Six.Cover
