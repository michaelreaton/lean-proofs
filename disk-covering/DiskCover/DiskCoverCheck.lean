import Mathlib

/-!
# Integer checkers for the 42-point disjoint unit disk certificate

All coordinates are natural numbers: a real centre `c` corresponds to the scaled, shifted point
`(R * c₀ + 2^27, R * c₁ + 2^27)` with `R = 65536000`, so a unit distance becomes `R` and the
input points (thousandths) become `65536 * x + 2^27`.  Boxes are closed rectangles with natural
corners.  Every checker here is a `Bool` function evaluated by the kernel; the soundness lemmas
live in `DiskCoverSound`.
-/

namespace DiskCover

/-- Squared unit distance in scaled coordinates. -/
def DD : Nat := 65536000 * 65536000

/-- A closed box `[a, b] × [c, d]`. -/
structure Box where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- `|u - v|` on naturals. -/
def adist (u v : Nat) : Nat := (u - v) + (v - u)

/-- Lower bound for the squared distance from a box to a point. -/
def lo (B : Box) (x y : Nat) : Nat :=
  ((B.a - x) + (x - B.b)) * ((B.a - x) + (x - B.b)) +
    ((B.c - y) + (y - B.d)) * ((B.c - y) + (y - B.d))

/-- Upper bound for the squared distance between points of two boxes. -/
def hi (A B : Box) : Nat :=
  max (adist A.a B.b) (adist A.b B.a) * max (adist A.a B.b) (adist A.b B.a) +
    max (adist A.c B.d) (adist A.d B.c) * max (adist A.c B.d) (adist A.d B.c)

/-- `A ⊆ B` for boxes. -/
def Box.sub (A B : Box) : Bool :=
  B.a ≤ A.a && A.b ≤ B.b && B.c ≤ A.c && A.d ≤ B.d

/-- Binary search trees keyed by natural numbers. -/
inductive BT (α : Type) where
  | leaf : BT α
  | node (l : BT α) (k : Nat) (v : α) (r : BT α) : BT α

/-- Lookup by key. -/
def BT.get {α : Type} : BT α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.get x else if k < x then r.get x else some v

/-- In-order list of values. -/
def BT.toList {α : Type} : BT α → List α
  | .leaf => []
  | .node l _ v r => l.toList ++ v :: r.toList

/-- In-order list of keys. -/
def BT.keys {α : Type} : BT α → List Nat
  | .leaf => []
  | .node l k _ r => l.keys ++ k :: r.keys

/-- One candidate mask: its number, its 42-bit mask, some of its bits (used to remove
overlapping masks), the hull of the centres admitting it, and masks whose hulls are too close. -/
structure Rec where
  idx : Nat
  mask : Nat
  pts : List Nat
  hull : Box
  partners : List Nat

/-- Find the number of the record with a given mask, searching by mask value. -/
def findMask : BT Rec → Nat → Option Nat
  | .leaf, _ => none
  | .node l _ v r, m => if m < v.mask then findMask l m else if v.mask < m then findMask r m
      else some v.idx

/-! ## Quadtree of centre boxes -/

/-- All OR-combinations of `2 ^ j` over sublists of `l`. -/
def subs : List Nat → List Nat
  | [] => [0]
  | j :: t => subs t ++ (subs t).map (fun z => z ||| 2 ^ j)

/-- A mask must occur in the table with a hull containing the box. -/
def maskOk (tab : BT Rec) (B : Box) (m : Nat) : Bool :=
  match findMask tab m with
  | none => false
  | some k =>
    match tab.get k with
    | none => false
    | some r => r.mask == m && B.sub r.hull

/-- Leaf: every nonempty mask `must ||| z` for `z` a combination of undecided bits occurs. -/
def leafOk (tab : BT Rec) (B : Box) (must : Nat) (und : List (Nat × Nat × Nat)) : Bool :=
  (subs (und.map (·.1))).all fun z => (must ||| z) == 0 || maskOk tab B (must ||| z)

/-- Decide undecided points against a box: drop excluded ones, move mandatory ones to `must`. -/
def upd (B : Box) : Nat → List (Nat × Nat × Nat) → Nat × List (Nat × Nat × Nat)
  | must, [] => (must, [])
  | must, (j, x, y) :: t =>
    if DD < lo B x y then upd B must t
    else if hi B ⟨x, x, y, y⟩ < DD then upd B (must ||| 2 ^ j) t
    else
      match upd B must t with
      | (m, u) => (m, (j, x, y) :: u)

/-- The quadtree check. -/
def qt (tab : BT Rec) : Nat → Box → Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, B, depth, must, und =>
    match upd B must und with
    | (m, u) =>
      if !u.isEmpty && (depth < 7 || 2 < u.length) then
        B.a < B.b && B.c < B.d &&
          (qt tab fuel ⟨B.a, (B.a + B.b) / 2, B.c, (B.c + B.d) / 2⟩ (depth + 1) m u &&
           qt tab fuel ⟨(B.a + B.b) / 2, B.b, B.c, (B.c + B.d) / 2⟩ (depth + 1) m u &&
           qt tab fuel ⟨B.a, (B.a + B.b) / 2, (B.c + B.d) / 2, B.d⟩ (depth + 1) m u &&
           qt tab fuel ⟨(B.a + B.b) / 2, B.b, (B.c + B.d) / 2, B.d⟩ (depth + 1) m u)
      else leafOk tab B m u

/-! ## Local refutation trees -/

/-- Replay a preorder tree on a list of boxes; `ms` are the masks of the local records,
`pt` the point table.  Instruction `w`: op `w % 4`, local index `(w / 4) % 8`, value `w / 32`. -/
def tr (pt : BT (Nat × Nat)) (ms : List Nat) : Nat → List Box → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, bs, w :: s =>
    let i := (w / 4) % 8
    let v := w / 32
    let B := bs.getD i ⟨0, 0, 0, 0⟩
    if w % 4 = 0 then
      match pt.get v with
      | none => none
      | some (x, y) =>
        if i < bs.length && (ms.getD i 0).testBit v && DD < lo B x y then some s else none
    else if w % 4 = 1 then
      if i < bs.length && v < bs.length && i != v && hi B (bs.getD v ⟨0, 0, 0, 0⟩) < 4 * DD
      then some s else none
    else if w % 4 = 2 then
      match tr pt ms fuel (bs.set i ⟨B.a, v, B.c, B.d⟩) s with
      | none => none
      | some s' => tr pt ms fuel (bs.set i ⟨v, B.b, B.c, B.d⟩) s'
    else
      match tr pt ms fuel (bs.set i ⟨B.a, B.b, B.c, v⟩) s with
      | none => none
      | some s' => tr pt ms fuel (bs.set i ⟨B.a, B.b, v, B.d⟩) s'

/-- Records of a list of numbers. -/
def recsOf (tab : BT Rec) : List Nat → Option (List Rec)
  | [] => some []
  | k :: t =>
    match tab.get k, recsOf tab t with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- A whole local tree for the tuple `ids`. -/
def treeOk (tab : BT Rec) (pt : BT (Nat × Nat)) (ids : List Nat) (s : List Nat) : Bool :=
  ids.Nodup &&
  match recsOf tab ids with
  | none => false
  | some rs => tr pt (rs.map (·.mask)) 200 (rs.map (·.hull)) s == some []

/-! ## Partition search -/

/-- Partner bits of a record. -/
def bitsOf : List Nat → Nat
  | [] => 0
  | p :: t => 2 ^ p ||| bitsOf t

/-- Masks overlapping a record, through some of its bits. -/
def ovl (supp : BT Nat) : List Nat → Nat
  | [] => 0
  | j :: t => (supp.get j).getD 0 ||| ovl supp t

/-- A tuple is fully chosen. -/
def allIn (C : Nat) : List Nat → Bool
  | [] => true
  | k :: t => C.testBit k && allIn C t

/-- The kids of one search node. -/
def kids (tab : BT Rec) (supp : BT Nat) (tup : BT (List Nat))
    (rec : Nat → Nat → Nat → List Nat → Option (List Nat)) (U L C : Nat) :
    Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, K, s => some (K, s)
  | n + 1, K, i :: tag :: s =>
    match tab.get i with
    | none => none
    | some r =>
      if tag = 0 then
        if r.mask &&& U == r.mask then
          match rec (U ^^^ r.mask) (L ^^^ (L &&& (ovl supp r.pts ||| bitsOf r.partners)))
              (C ||| 2 ^ i) s with
          | none => none
          | some s' => kids tab supp tup rec U L C n (K ||| 2 ^ i) s'
        else none
      else
        match tup.get (tag - 1) with
        | none => none
        | some ids => if allIn (C ||| 2 ^ i) ids then kids tab supp tup rec U L C n (K ||| 2 ^ i) s
            else none
  | _ + 1, _, _ => none

/-- One search node: pivot `j`, kid count `n`, then the kids. -/
def node (tab : BT Rec) (supp : BT Nat) (tup : BT (List Nat)) :
    Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, U, L, C, j :: n :: s =>
    if j < 42 && U.testBit j then
      match supp.get j with
      | none => none
      | some sj =>
        match kids tab supp tup (node tab supp tup fuel) U L C n 0 s with
        | none => none
        | some (K, s') => if (L &&& sj) &&& K == L &&& sj then some s' else none
    else none
  | _ + 1, _, _, _, _ => none

end DiskCover
