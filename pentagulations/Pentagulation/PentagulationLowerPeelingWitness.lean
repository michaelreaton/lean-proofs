import Pentagulation.PentagulationLowerPeelingSearch
import Pentagulation.PentagulationLowerDiskMirror
import Pentagulation.PentagulationLowerDiskPeelingBase

/-!
# Peeling soundness from peeling witnesses

A *peeling witness* for a profile records one branch of `step`: the surplus
spent at the pivot, the detour positions, the link positions that meet the old
boundary and their old indices, and for every region between consecutive
joints its two end codes and surplus, together with a disk whose boundary word
is the region's child word (a single edge needs no disk).

`peelingSound_of_witness` proves `LowerBridge.PeelingSound` from the statement
that every disk word with at least three boundary positions has a witness whose
child disks have fewer vertices. The proof is an induction on the search depth;
normalized child words are handled by rotation and reflection of the child disk.
-/

namespace Pentagulation.LowerProfiles

open private selections interval fans splits fill Segment Fan Split VertexCode.radialCost
  VertexCode.tagged Segment.mk Split.mk Fan.mk from Pentagulation.PentagulationLowerProfiles
open private Pentagulation.LowerProfiles.segments
  from Pentagulation.PentagulationLowerProfiles

namespace PeelingSearch

open LowerBridge

/-- `q` is the boundary word, from some outer dart, of a disk with fewer than `n`
vertices satisfying the hypotheses of peeling soundness. -/
def IsDiskWord (n : ℕ) (q : Profile) : Prop :=
  ∃ (V D F : Type) (_ : Fintype V) (_ : Fintype D) (_ : Fintype F)
    (_ : DecidableEq V) (_ : DecidableEq D) (_ : DecidableEq F)
    (K : Disk V D F) (tag : V → Bool) (d₀ : D),
    K.Regular ∧ K.Proper ∧ K.TagSafe tag ∧ K.face d₀ = none ∧ Fintype.card V < n ∧
      q = ⟨K.boundaryWord tag d₀, K.surplus⟩

/-- Peeling soundness below a given search depth. -/
def SoundAt (depth : ℕ) : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F]
    (K : Disk V D F) (tag : V → Bool), K.Regular → K.Proper → K.TagSafe tag →
    ∀ d₀, K.face d₀ = none → Fintype.card V < depth →
      search depth ⟨K.boundaryWord tag d₀, K.surplus⟩ = true

theorem foldl_choose_mem {α : Type*} (r : α → α → Bool) (x : α) (xs : List α) :
    xs.foldl (fun a b => if r a b then b else a) x = x ∨
      xs.foldl (fun a b => if r a b then b else a) x ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : r x a = true
    · rw [if_pos h]
      exact (ih a).elim (fun he => Or.inr (List.mem_cons.mpr (Or.inl he)))
        (fun hj => Or.inr (List.mem_cons_of_mem _ hj))
    · rw [if_neg h]
      exact (ih x).imp_right (List.mem_cons_of_mem _)

theorem profile_ext {p q : Profile} (hr : p.rim = q.rim) (hs : p.surplus = q.surplus) : p = q := by
  cases p
  cases q
  simp_all

theorem normalize_surplus (p : Profile) : p.normalize.surplus = p.surplus := rfl

theorem normalize_rim_perm (p : Profile) : p.normalize.rim.Perm p.rim := by
  let rotations (xs : List ℕ) := (List.range xs.length).map fun i => xs.drop i ++ xs.take i
  rcases foldl_choose_mem (fun a b : List ℕ => compare b a == .lt) p.rim
      (rotations p.rim ++ rotations p.rim.reverse) with he | hm
  · change (List.foldl _ p.rim _).Perm p.rim
    rw [he]
  · change List.foldl _ p.rim _ ∈ _ at hm
    change (List.foldl _ p.rim _).Perm p.rim
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨i, -, hw⟩ := List.mem_map.mp h
      rw [← hw]
      exact (List.perm_append_comm).trans (by rw [List.take_append_drop])
    · obtain ⟨i, -, hw⟩ := List.mem_map.mp h
      rw [← hw]
      exact ((List.perm_append_comm).trans (by rw [List.take_append_drop])).trans
        (List.reverse_perm _)

theorem search_normalize_edge (p : Profile) (he : p.edge = true) (depth : ℕ) (hd : 0 < depth) :
    search depth p.normalize = true := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hperm := normalize_rim_perm p
  have he' : p.normalize.edge = true := by
    simp only [Profile.edge, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he ⊢
    refine ⟨⟨by rw [normalize_surplus]; exact he.1.1, by rw [hperm.length_eq]; exact he.1.2⟩,
      fun x hx => he.2 x (hperm.mem_iff.mp hx)⟩
  simp only [search, step, he', Bool.true_or]

section Normalize

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq D]
  [DecidableEq F]

/-- The depth-indexed form of `Disk.search_normalize_of_peelingSound`. -/
theorem search_normalize_of_soundAt {depth : ℕ} (sound : SoundAt depth) (K : Disk V D F)
    (tag : V → Bool) (d : D) (hd : K.face d = none)
    (hreg : K.Regular) (hproper : K.Proper) (hTag : K.TagSafe tag)
    (hdepth : Fintype.card V < depth) :
    search depth (⟨K.boundaryWord tag d, K.surplus⟩ : Profile).normalize = true := by
  let w := K.boundaryWord tag d
  let rotations (x : List ℕ) := (List.range x.length).map fun i => x.drop i ++ x.take i
  let q := (⟨w, K.surplus⟩ : Profile).normalize
  have hs : q.surplus = K.surplus := rfl
  rcases foldl_choose_mem (fun a b : List ℕ => compare b a == .lt) w
      (rotations w ++ rotations w.reverse) with he | hm
  · have hq : q = ⟨w, K.surplus⟩ := profile_ext he hs
    change search depth q = true
    rw [hq]
    exact sound V D F K tag hreg hproper hTag d hd hdepth
  change q.rim ∈ rotations w ++ rotations w.reverse at hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨i, hi, hw⟩ := List.mem_map.mp h
    have hlen : w.length = K.boundaryLength := by simp [w, Disk.boundaryWord]
    have hi' : i ≤ K.boundaryLength := Nat.le_of_lt ((hlen ▸ List.mem_range.mp hi))
    have hq : q = ⟨K.boundaryWord tag ((K.next^[i]) d), K.surplus⟩ :=
      profile_ext (hw.symm.trans (K.boundaryWord_rotate tag d hd i hi').symm) hs
    change search depth q = true
    rw [hq]
    exact sound V D F K tag hreg hproper hTag _ ((K.face_iterate ..).trans hd) hdepth
  · obtain ⟨e, he, hword⟩ := K.exists_mirrorWord_reverse tag d hd
    obtain ⟨i, hi, hw⟩ := List.mem_map.mp h
    have hlen : w.reverse.length = K.mirror.boundaryLength := by
      simp [w, Disk.boundaryWord, K.mirror_boundaryLength]
    have hi' : i ≤ K.mirror.boundaryLength := Nat.le_of_lt ((hlen ▸ List.mem_range.mp hi))
    have hq : q = ⟨K.mirror.boundaryWord tag ((K.mirror.next^[i]) e), K.mirror.surplus⟩ := by
      apply profile_ext _ (hs.trans K.mirror_surplus.symm)
      rw [K.mirror.boundaryWord_rotate tag e he i hi', hword]
      exact hw.symm
    change search depth q = true
    rw [hq]
    exact sound V D F K.mirror tag (K.mirror_regular hreg) (K.mirror_proper hproper)
      (K.mirror_tagSafe tag hTag) _ ((K.mirror.face_iterate ..).trans he) hdepth

end Normalize

theorem search_normalize_of_isDiskWord {depth : ℕ} (sound : SoundAt depth) {q : Profile}
    (hq : IsDiskWord depth q) : search depth q.normalize = true := by
  obtain ⟨V, D, F, _, _, _, _, _, _, K, tag, d₀, hreg, hprop, htag, hd, hcard, rfl⟩ := hq
  exact search_normalize_of_soundAt sound K tag d₀ hd hreg hprop htag hcard

/-! ### The witness -/

/-- Number of link positions strictly between the two ends of the link. -/
def slots (p : Profile) (spent : ℕ) : ℕ := p.rim.head! / 2 - 2 + spent

def permitted (p : Profile) (spent : ℕ) (omits : List ℕ) : List ℕ :=
  (interval 1 (slots p spent + 1)).filter fun j =>
    !(VertexCode.tagged p.rim.head! && !omits.contains j && p.rim.tail.all VertexCode.tagged)

/-- The joints `(link position, old index)` from the first old vertex to the last. -/
def joints (p : Profile) (spent : ℕ) (shared oldShared : List ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: shared.zip oldShared ++ [(slots p spent + 1, p.rim.tail.length - 1)]

def segMiddle (old : List ℕ) (l r : ℕ × ℕ) : List ℕ := (old.drop (l.2 + 1)).take (r.2 - l.2 - 1)

def segNew (omits : List ℕ) (l r : ℕ × ℕ) : List ℕ :=
  (interval (l.1 + 1) r.1).reverse.map fun x => 10 - VertexCode.radialCost (!omits.contains x)

def segRight (old omits : List ℕ) (r : ℕ × ℕ) : ℕ :=
  old[r.2]! - VertexCode.radialCost (!omits.contains r.1)

theorem segOf_eq (old omits : List ℕ) (l r : ℕ × ℕ) :
    segOf old omits l r = Segment.mk (segMiddle old l r) (segNew omits l r) (segRight old omits r) :=
  rfl

/-- Conditions on one region, with `budget` and `inside` the totals still to be
distributed from this region on. -/
structure RegionOK (n : ℕ) (m nw : List ℕ) (right : ℕ) (last : Bool)
    (left ending spent budget inside nextLeft : ℕ) : Prop where
  left_min : (if single m nw then 1 else 2) ≤ left / 2
  left_single : single m nw = true → left / 2 = 1
  ending_mem : ending ∈ (if last then [right] else
    (interval (if single m nw then 1 else 2) (right / 2)).map (fun d => 2 * d + right % 2))
  ending_single : single m nw = true → ending / 2 = 1
  spent_single : single m nw = true → spent = 0
  spent_le : spent ≤ budget
  euler : single m nw = false →
    4 * (splitChild m nw left ending spent).rim.length ≤
      (splitChild m nw left ending spent).verticesBeforeSubtraction
  inside_le : childInside m nw left ending spent ≤ inside
  last_eq : last = true → childInside m nw left ending spent = inside ∧ spent = budget
  child : single m nw = false → IsDiskWord n (splitChild m nw left ending spent)
  next : nextLeft = right - ending + right % 2

/-- One accepting branch of `step` on `p`, with child disks of fewer than `n` vertices. -/
structure PeelWitness (p : Profile) (n : ℕ) where
  spent : ℕ
  omits : List ℕ
  shared : List ℕ
  oldShared : List ℕ
  left : ℕ → ℕ
  ending : ℕ → ℕ
  cspent : ℕ → ℕ
  viable : p.viable = true
  spent_le : spent ≤ p.surplus
  omits_mem : omits ∈ selections (interval 1 (slots p spent + 1)) spent
  reused_ge : slots p spent - p.inside ≤ shared.length
  reused_le_permitted : shared.length ≤ (permitted p spent omits).length
  reused_le : shared.length ≤ p.rim.tail.length - 1 - 1
  shared_mem : shared ∈ selections (permitted p spent omits) shared.length
  oldShared_mem : oldShared ∈ selections (interval 1 (p.rim.tail.length - 1)) shared.length
  oldShared_length : oldShared.length = shared.length
  no_tag : (shared.zip oldShared).any (fun x => VertexCode.tagged p.rim.head! &&
        !omits.contains x.1 && VertexCode.tagged p.rim.tail[x.2]!) = false
  no_bad : NoBad p.rim.tail (joints p spent shared oldShared)
  left_zero : left 0 = p.rim.tail.head! - 2
  regions : ∀ r ≤ shared.length,
    RegionOK n
      (segMiddle p.rim.tail (joints p spent shared oldShared)[r]!
        (joints p spent shared oldShared)[r + 1]!)
      (segNew omits (joints p spent shared oldShared)[r]! (joints p spent shared oldShared)[r + 1]!)
      (segRight p.rim.tail omits (joints p spent shared oldShared)[r + 1]!)
      (decide (r = shared.length)) (left r) (ending r) (cspent r)
      (∑ q ∈ Finset.Ico r (shared.length + 1), cspent q)
      (∑ q ∈ Finset.Ico r (shared.length + 1),
        childInside
          (segMiddle p.rim.tail (joints p spent shared oldShared)[q]!
            (joints p spent shared oldShared)[q + 1]!)
          (segNew omits (joints p spent shared oldShared)[q]! (joints p spent shared oldShared)[q + 1]!)
          (left q) (ending q) (cspent q))
      (left (r + 1))
  budget_sum : ∑ q ∈ Finset.range (shared.length + 1), cspent q = p.surplus - spent
  inside_sum : ∑ q ∈ Finset.range (shared.length + 1),
      childInside
        (segMiddle p.rim.tail (joints p spent shared oldShared)[q]!
          (joints p spent shared oldShared)[q + 1]!)
        (segNew omits (joints p spent shared oldShared)[q]! (joints p spent shared oldShared)[q + 1]!)
        (left q) (ending q) (cspent q) =
    p.inside + shared.length - slots p spent

theorem segList_length (old omits : List ℕ) : ∀ l : List (ℕ × ℕ),
    (segList old omits l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: r :: rest => by
    simp only [segList, List.length_cons, segList_length old omits (r :: rest)]
    omega

theorem segList_drop (old omits : List ℕ) (l : List (ℕ × ℕ)) (r : ℕ) (hr : r + 1 < l.length) :
    segList old omits (l.drop r) = segOf old omits l[r]! l[r + 1]! :: segList old omits (l.drop (r + 1)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega : r + 1 < l.length)]
  simp only [segList, getElem!_pos l r (by omega), getElem!_pos l (r + 1) hr]

theorem segList_drop_last (old omits : List ℕ) (l : List (ℕ × ℕ)) (r : ℕ) (hr : l.length ≤ r + 1) :
    segList old omits (l.drop r) = [] := by
  have h := segList_length old omits (l.drop r)
  simp only [List.length_drop] at h
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem joints_length (p : Profile) (spent : ℕ) (shared oldShared : List ℕ)
    (h : oldShared.length = shared.length) :
    (joints p spent shared oldShared).length = shared.length + 2 := by
  simp [joints, List.length_zip, h]

/-- A witness makes `step` accept, given acceptance of the normalized child words. -/
theorem step_of_witness {p : Profile} {n : ℕ} (W : PeelWitness p n) (hn : 0 < n)
    (sound : SoundAt n) : step (fun q => search n q.normalize) p = true := by
  let J := joints p W.spent W.shared W.oldShared
  let R := W.shared.length
  have hJ : J.length = R + 2 := joints_length p W.spent W.shared W.oldShared W.oldShared_length
  let ci (q : ℕ) := childInside (segMiddle p.rim.tail J[q]! J[q + 1]!) (segNew W.omits J[q]! J[q + 1]!)
    (W.left q) (W.ending q) (W.cspent q)
  have key : ∀ k ≤ R + 1, fill (fun q => search n q.normalize)
      (segList p.rim.tail W.omits (J.drop (R + 1 - k))) (W.left (R + 1 - k))
      (∑ q ∈ Finset.Ico (R + 1 - k) (R + 1), W.cspent q)
      (∑ q ∈ Finset.Ico (R + 1 - k) (R + 1), ci q) = true := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]
      rw [segList_drop_last p.rim.tail W.omits J (R + 1) (by omega)]
      exact fill_nil _ _
    | succ k ih =>
      have ih := ih (by omega)
      set r := R + 1 - (k + 1) with hr
      have hr1 : R + 1 - k = r + 1 := by omega
      rw [hr1] at ih
      have hreg := W.regions r (by omega)
      rw [segList_drop _ _ _ r (by omega), segOf_eq]
      set B := ∑ q ∈ Finset.Ico (r + 1) (R + 1), W.cspent q
      set I := ∑ q ∈ Finset.Ico (r + 1) (R + 1), ci q
      have hB : ∑ q ∈ Finset.Ico r (R + 1), W.cspent q = W.cspent r + B :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hI : ∑ q ∈ Finset.Ico r (R + 1), ci q = ci r + I :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hlastiff : (segList p.rim.tail W.omits (J.drop (r + 1))).isEmpty = decide (r = R) := by
        have hl := segList_length p.rim.tail W.omits (J.drop (r + 1))
        simp only [List.length_drop, hJ] at hl
        by_cases h : r = R
        · simp only [h, decide_true, List.isEmpty_iff] at hl ⊢
          exact List.eq_nil_of_length_eq_zero (by omega)
        · simp only [h, decide_false, List.isEmpty_eq_false_iff_exists_mem]
          exact List.exists_mem_of_length_pos (by omega)
      have hsle : W.cspent r ≤ W.cspent r + B := Nat.le_add_right _ _
      have hile : ci r ≤ ci r + I := Nat.le_add_right _ _
      have hmem := mem_splits (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
        (segRight p.rim.tail W.omits J[r + 1]!) (decide (r = R)) (W.left r) (W.cspent r + B)
        (ci r + I) (W.ending r) (W.cspent r) hreg.left_min hreg.left_single hreg.ending_mem
        hreg.ending_single (by
          by_cases hs : single (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
          · rw [if_pos hs, hreg.spent_single hs]; omega
          · rw [if_neg hs]; omega) hreg.euler hile (by
          intro h
          have hR : r = R := by simpa using h
          have hempty : Finset.Ico (r + 1) (R + 1) = ∅ := by simp [hR]
          have hB0 : B = 0 := by simp only [B, hempty, Finset.sum_empty]
          have hI0 : I = 0 := by simp only [I, hempty, Finset.sum_empty]
          rw [hB0, hI0]
          exact ⟨rfl, rfl⟩)
      rw [← hreg.next, show W.cspent r + B - W.cspent r = B by omega,
        show ci r + I - ci r = I by omega, ← hlastiff] at hmem
      rw [hB, hI]
      refine fill_cons _ _ _ _ _ _ _ _ _ _ hmem ?_ ih
      by_cases hs : single (segMiddle p.rim.tail J[r]! J[r + 1]!) (segNew W.omits J[r]! J[r + 1]!)
      · apply search_normalize_edge _ _ n hn
        have hl := hreg.left_single hs
        have he := hreg.ending_single hs
        have hsp := hreg.spent_single hs
        simp only [single, Bool.and_eq_true, List.isEmpty_iff] at hs
        unfold splitChild
        rw [hs.1, hs.2, hsp]
        simp [Profile.edge, hl, he]
      · exact search_normalize_of_isDiskWord sound (hreg.child (by simpa using hs))
  have hall := key (R + 1) le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hall
  apply step_true _ p W.viable _ _ _ _ (mem_fans p W.spent W.omits R W.shared W.oldShared _
    W.spent_le W.omits_mem W.reused_ge W.reused_le_permitted W.reused_le W.shared_mem
    W.oldShared_mem W.no_tag (segments_eq _ _ _ W.no_bad))
  have e1 : p.surplus - W.spent = ∑ q ∈ Finset.Ico 0 (R + 1), W.cspent q := by
    rw [← Finset.range_eq_Ico]; exact W.budget_sum.symm
  have e2 : p.inside + R - (p.rim.head! / 2 - 2 + W.spent) = ∑ q ∈ Finset.Ico 0 (R + 1), ci q := by
    rw [← Finset.range_eq_Ico]; exact W.inside_sum.symm
  rw [← W.left_zero, e1, e2]
  exact hall

theorem IsDiskWord.mono {n n' : ℕ} (h : n ≤ n') {q : Profile} (hq : IsDiskWord n q) :
    IsDiskWord n' q := by
  obtain ⟨V, D, F, i1, i2, i3, i4, i5, i6, K, tag, d₀, h1, h2, h3, h4, h5, h6⟩ := hq
  exact ⟨V, D, F, i1, i2, i3, i4, i5, i6, K, tag, d₀, h1, h2, h3, h4, by omega, h6⟩

/-- Weakening the vertex bound on the child disks. -/
def PeelWitness.mono {p : Profile} {n n' : ℕ} (h : n ≤ n') (W : PeelWitness p n) :
    PeelWitness p n' where
  spent := W.spent
  omits := W.omits
  shared := W.shared
  oldShared := W.oldShared
  left := W.left
  ending := W.ending
  cspent := W.cspent
  viable := W.viable
  spent_le := W.spent_le
  omits_mem := W.omits_mem
  reused_ge := W.reused_ge
  reused_le_permitted := W.reused_le_permitted
  reused_le := W.reused_le
  shared_mem := W.shared_mem
  oldShared_mem := W.oldShared_mem
  oldShared_length := W.oldShared_length
  no_tag := W.no_tag
  no_bad := W.no_bad
  left_zero := W.left_zero
  regions r hr :=
    let R := W.regions r hr
    { R with child := fun hs => (R.child hs).mono h }
  budget_sum := W.budget_sum
  inside_sum := W.inside_sum

/-- The geometric content of peeling soundness: every disk word of boundary
length at least three has a peeling witness with smaller child disks. -/
def WitnessesExist : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F]
    (K : Disk V D F) (tag : V → Bool), K.Regular → K.Proper → K.TagSafe tag →
    ∀ d₀, K.face d₀ = none → 3 ≤ K.boundaryLength →
      Nonempty (PeelWitness ⟨K.boundaryWord tag d₀, K.surplus⟩ (Fintype.card V))

theorem soundAt_of_witnesses (hW : WitnessesExist) : ∀ n, SoundAt n := by
  intro n
  induction n with
  | zero =>
    intro V D F _ _ _ _ _ _ K tag _ _ _ d₀ _ hcard
    omega
  | succ n ih =>
    intro V D F _ _ _ _ _ _ K tag hreg hprop htag d₀ hd hcard
    by_cases hb : K.boundaryLength = 2
    · exact K.search_of_boundaryLength_two hb tag d₀ hd (Nat.succ_pos n)
    have hb3 : 3 ≤ K.boundaryLength := by have := K.boundaryLength_ge_two; omega
    obtain ⟨W⟩ := hW V D F K tag hreg hprop htag d₀ hd hb3
    have hv := K.card_interior_add_boundary
    rw [search]
    exact step_of_witness (W.mono (by omega)) (by omega) ih

/-- `PeelingSound` reduced to the existence of peeling witnesses. -/
theorem peelingSound_of_witnesses (hW : WitnessesExist) : PeelingSound := by
  intro V D F _ _ _ _ _ _ K tag hreg hprop htag d₀ hd depth hdepth
  exact soundAt_of_witnesses hW depth V D F K tag hreg hprop htag d₀ hd hdepth

end PeelingSearch

end Pentagulation.LowerProfiles
