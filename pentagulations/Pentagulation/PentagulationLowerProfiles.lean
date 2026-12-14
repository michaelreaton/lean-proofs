import Mathlib

/-!
# A reflection checker for abstract disk profiles

This module defines the finite peeling recurrence, and proves that a closed
table of rejected states certifies rejection at every recursion depth.
The interpretation of this recurrence in a combinatorial disk is separate.
-/

namespace Pentagulation.LowerProfiles

/-- A rim position is coded by twice its degree plus its original-rim bit. -/
structure Profile where
  rim : List ℕ
  surplus : ℕ
  deriving DecidableEq, Repr

def Profile.verticesBeforeSubtraction (p : Profile) : ℕ :=
  6 + 2 * p.surplus + (p.rim.map (· / 2)).sum

def Profile.inside (p : Profile) : ℕ :=
  p.verticesBeforeSubtraction - 4 * p.rim.length

def Profile.edge (p : Profile) : Bool :=
  p.surplus == 0 && p.rim.length == 2 && p.rim.all (fun d => d / 2 == 1)

/-- Necessary Euler, degree and edge-count tests for a non-edge state. -/
def Profile.viable (p : Profile) : Bool :=
  let b := p.rim.length
  let t := p.inside
  let maxEdges := if t < 3 then t * (t - 1) / 2 else 3 * t - 6
  3 ≤ b && 4 * b ≤ p.verticesBeforeSubtraction &&
    p.rim.all (fun d => 2 ≤ d / 2 && d / 2 < b + t) &&
    5 * t ≤ 2 * maxEdges + (p.rim.map (fun d => min t (d / 2 - 2))).sum

def Profile.normalize (p : Profile) : Profile :=
  let rotations (xs : List ℕ) := (List.range xs.length).map fun i => xs.drop i ++ xs.take i
  let rims := rotations p.rim ++ rotations p.rim.reverse
  { p with rim := rims.foldl (fun a b => if compare b a == .lt then b else a) p.rim }

private def selections {α : Type} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: as, k + 1 => (selections as k).map (a :: ·) ++ selections as (k + 1)

private def interval (lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo)).map (lo + ·)

private def VertexCode.radialCost (radial : Bool) : ℕ :=
  if radial then 2 else 0

private def VertexCode.tagged (code : ℕ) : Bool :=
  code % 2 == 1

private structure Segment where
  middle : List ℕ
  newRim : List ℕ
  right : ℕ

private def segments (old : List ℕ) (omits : List ℕ) :
    List (ℕ × ℕ) → Option (List Segment)
  | left :: right :: rest => do
    let remaining ← segments old omits (right :: rest)
    let (u, i) := left
    let (w, j) := right
    if w == u + 1 && j != i + 1 &&
        VertexCode.tagged old[i]! && VertexCode.tagged old[j]! then
      none
    else
      let middle := (old.drop (i + 1)).take (j - i - 1)
      let newRim := (interval (u + 1) w).reverse.map fun x =>
        10 - VertexCode.radialCost (!omits.contains x)
      let right := old[j]! - VertexCode.radialCost (!omits.contains w)
      some (⟨middle, newRim, right⟩ :: remaining)
  | _ => some []

private structure Fan where
  segments : List Segment
  left : ℕ
  budget : ℕ
  inside : ℕ

private def fans (p : Profile) : List Fan := Id.run do
  let first := p.rim.head!
  let old := p.rim.tail
  let last := old.length - 1
  let inner := p.inside
  let mut result := []
  for spent in List.range (p.surplus + 1) do
    let slots := first / 2 - 2 + spent
    for omits in selections (interval 1 (slots + 1)) spent do
      let permitted := (interval 1 (slots + 1)).filter fun j =>
        !(VertexCode.tagged first && !omits.contains j && old.all VertexCode.tagged)
      for reused in interval (slots - inner) (min permitted.length (last - 1) + 1) do
        for shared in selections permitted reused do
          for oldShared in selections (interval 1 last) reused do
            let paired := shared.zip oldShared
            if paired.any (fun (j, i) =>
                VertexCode.tagged first && !omits.contains j && VertexCode.tagged old[i]!) then
              continue
            let joints := (0, 0) :: paired ++ [(slots + 1, last)]
            if let some parts := segments old omits joints then
              result := ⟨parts, old.head! - 2, p.surplus - spent, inner + reused - slots⟩ :: result
  return result

private structure Split where
  child : Profile
  nextLeft : ℕ
  budget : ℕ
  inside : ℕ

private def splits (s : Segment) (last : Bool) (left budget inside : ℕ) : List Split := Id.run do
  let single := s.middle.isEmpty && s.newRim.isEmpty
  let minimum := if single then 1 else 2
  if left / 2 < minimum || (single && left / 2 != 1) then
    return []
  let endDegrees := if last then [s.right] else
    (interval minimum (s.right / 2)).map fun d => 2 * d + s.right % 2
  let mut result := []
  for ending in endDegrees do
    if single && ending / 2 != 1 then
      continue
    let rim := left :: s.middle ++ ending :: s.newRim
    for spent in List.range (if single then 1 else budget + 1) do
      let child : Profile := ⟨rim, spent⟩
      let t := if single then 0 else child.inside
      if !single && child.verticesBeforeSubtraction < 4 * rim.length then
        continue
      if t ≤ inside && (!last || (t == inside && spent == budget)) then
        result := ⟨child, s.right - ending + s.right % 2, budget - spent, inside - t⟩ :: result
  return result

private def fill (accepts : Profile → Bool) :
    List Segment → ℕ → ℕ → ℕ → Bool
  | [], _, budget, inside => budget == 0 && inside == 0
  | first :: rest, left, budget, inside =>
    (splits first rest.isEmpty left budget inside).any fun s =>
      accepts s.child && fill accepts rest s.nextLeft s.budget s.inside

/-- One layer of the recurrence checks all fans and degree splits. -/
def step (accepts : Profile → Bool) (p : Profile) : Bool :=
  p.edge || (p.viable && (fans p).any fun f => fill accepts f.segments f.left f.budget f.inside)

/-- Recursive finite search with a depth parameter and dihedral normalization. -/
def search : ℕ → Profile → Bool
  | 0, _ => false
  | depth + 1, p => step (fun q => search depth q.normalize) p

private theorem fill_monotone {a b : Profile → Bool} (hab : ∀ p, a p = true → b p = true)
    (parts : List Segment) (left budget inside : ℕ)
    (h : fill a parts left budget inside = true) :
    fill b parts left budget inside = true := by
  induction parts generalizing left budget inside with
  | nil => exact h
  | cons first rest ih =>
    simp only [fill, List.any_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨s, hs, ha, hf⟩ := h
    exact ⟨s, hs, hab _ ha, ih _ _ _ hf⟩

theorem step_monotone {a b : Profile → Bool} (hab : ∀ p, a p = true → b p = true)
    {p : Profile} (h : step a p = true) : step b p = true := by
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
  rcases h with he | ⟨hv, f, hf, ha⟩
  · exact Or.inl he
  · exact Or.inr ⟨hv, f, hf, fill_monotone hab _ _ _ _ ha⟩

/-- Exact profile keys, stored in a search tree. A malformed placement can
make a key unreachable but cannot create a false lookup. -/
inductive Table
  | empty
  | branch (key : Profile) (left right : Table)

def Table.keys : Table → List Profile
  | .empty => []
  | .branch key left right => key :: left.keys ++ right.keys

private def Profile.order (a b : Profile) : Ordering :=
  (compare a.surplus b.surplus).then (compare a.rim b.rim)

def Table.contains (p : Profile) : Table → Bool
  | .empty => false
  | .branch key left right =>
    if p == key then true
    else if p.order key == .lt then left.contains p
    else right.contains p

theorem Table.mem_keys_of_contains {p : Profile} {table : Table}
    (h : table.contains p = true) : p ∈ table.keys := by
  induction table with
  | empty => simp [contains] at h
  | branch key left right ihl ihr =>
    simp only [contains] at h
    split at h
    · simp_all [keys]
    · split at h
      · simp [keys, ihl h]
      · simp [keys, ihr h]

/-- A cheap rejection test and a lookup in the supplied certificate table. -/
def Table.blocked (table : Table) (p : Profile) : Bool :=
  (!p.edge && !p.viable) || table.contains p

/-- The check for one certificate key. All branches must have a rejected child. -/
def Table.check (table : Table) (key : Profile) : Bool :=
  !(step (fun p => !table.blocked p.normalize) key)

/-- Check an entire subtree against the same oracle table. -/
def Table.checkTree (oracle : Table) : Table → Bool
  | .empty => true
  | .branch key left right => oracle.check key && oracle.checkTree left && oracle.checkTree right

theorem Table.checked_of_checkTree (oracle tree : Table) (h : oracle.checkTree tree = true) :
    ∀ p ∈ tree.keys, oracle.check p = true := by
  induction tree with
  | empty => simp [keys]
  | branch key left right hl hr =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro p hp
    simp only [keys, List.mem_cons, List.mem_append] at hp
    rcases hp with (rfl | hp) | hp
    · exact h.1.1
    · exact hl h.1.2 p hp
    · exact hr h.2 p hp

theorem Table.search_eq_false_of_checked {table : Table}
    (checked : ∀ p ∈ table.keys, table.check p = true)
    {p : Profile} (hp : table.blocked p = true) (depth : ℕ) :
    search depth p = false := by
  induction depth generalizing p with
  | zero => rfl
  | succ depth ih =>
    rw [search]
    have hstep : step (fun q => !table.blocked q.normalize) p = false := by
      simp only [blocked, Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with ⟨he, hv⟩ | ht
      · have he' : p.edge = false := by cases h : p.edge <;> simp_all
        have hv' : p.viable = false := by cases h : p.viable <;> simp_all
        simp [step, he', hv']
      · simpa [check] using checked _ (mem_keys_of_contains ht)
    cases he : step (fun q => search depth q.normalize) p with
    | false => rfl
    | true =>
      have implication (q : Profile) (hq : search depth q.normalize = true) :
          !table.blocked q.normalize = true := by
        cases h : table.blocked q.normalize with
        | false => rfl
        | true => simp [ih h] at hq
      have h := step_monotone implication he
      simp [hstep] at h

private def allowedTerminal (excess length : ℕ) (marks : List ℕ) (a z : ℕ) : Bool :=
  let special := marks.length
  if excess + special ≤ 1 then
    excess == 1 && special == 0 && length == 6 && a == 3 && z == 3
  else
    let first := marks.contains 0
    let last := marks.contains (length - 1)
    if first && last then
      excess == 0 && special == 2 && length == 5 && a == 4 && z == 4
    else if first || last then
      let (s, o) := if first then (a, z) else (z, a)
      excess == 1 && special == 1 && ((s == 3 && o == 3) || (s == 4 && (o == 2 || o == 3)))
    else
      !(a == 2 && z == 2) || (excess == 2 && special == 0 && length == 7)

/-- Terminal roots at the given boundary length that violate an entry in the
terminal table. The complement test consists of just the cost-three row
with two special ends of degree two. -/
def terminalTests (length maximumCost : ℕ) (complement : Bool) : List Profile := Id.run do
  let mut result := []
  for excess in List.range (maximumCost + 1) do
    for special in List.range (maximumCost + 1 - excess) do
      for marks in selections (List.range length) special do
        if complement && !(excess == 1 && marks == [0, length - 1]) then
          continue
        let degree (i : ℕ) := if marks.contains i then 5 else 4
        for a in interval 2 (degree 0) do
          for z in interval 2 (degree (length - 1)) do
            if complement then
              if a != 2 || z != 2 then
                continue
            else
              if (marks.isEmpty && a > z) || allowedTerminal excess length marks a z then
                continue
            let rim := (a :: (interval 1 (length - 1)).map degree ++ [z]).map (fun d => 2 * d + 1)
            let profile : Profile := ⟨rim, excess⟩
            if 0 < profile.inside && (rim.map (fun d => d / 2 - 2)).sum ≤ 5 * profile.inside then
              result := profile :: result
  return result

theorem Table.reject_terminalTests {table : Table} {length maximumCost : ℕ} {complement : Bool}
    (closed : table.checkTree table = true)
    (roots : (terminalTests length maximumCost complement).all
        (fun p => table.blocked p.normalize) = true)
    {p : Profile} (hp : p ∈ terminalTests length maximumCost complement) (depth : ℕ) :
    search depth p.normalize = false :=
  table.search_eq_false_of_checked (table.checked_of_checkTree table closed)
    (List.all_eq_true.mp roots _ hp) depth

end Pentagulation.LowerProfiles
