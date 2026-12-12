import UnilluminableRooms.UnilluminableRoomsTiles

/-!
# Unilluminable rooms: the exhaustive search over short boundary walks

`explore` enumerates closed walks along tile edges that start at a lexicographically least
vertex `s` in `{0,1}²`, satisfy the corner condition (the walk turns at every B- or C-point),
have at most nine turns, and visit no vertex twice.  At every closed walk it checks, with the
column parity fill, that at most one A-point of the bounding box has all eight of its tiles
inside.

For kernel speed, points are coded as natural numbers `(x+32)·64 + (y+32)`, the visited set is
a bit mask, and two prunes cut the search: the Chebyshev distance home (each remaining side
covers at most two steps) and an exact table `φ` of the least number of turns needed to return
home, packed four bits per entry into one natural number and certified by a local check.
-/

namespace UnilluminableRooms

/-! ### Integer-level helpers used by the final check -/

/-- `o` is a column key `(i, h')` with `h ≤ h'`. -/
def keyGEB (o : Option (ℤ × ℤ)) (i h : ℤ) : Bool :=
  match o with
  | some k => k.1 == i && decide (h ≤ k.2)
  | none => false

/-- Cyclic consecutive pairs of a list. -/
def pairsC (L : List Pt) : List (Pt × Pt) := L.zip (L.tail ++ L.take 1)

/-- Number of boundary edges in column `i` at heights `≥ h`. -/
def colCntL (P : List (Pt × Pt)) (i h : ℤ) : ℕ :=
  P.countP (fun pq => keyGEB (stepKey pq.1 pq.2) i h)

/-- All eight tiles at `s` have odd column count, i.e. lie inside. -/
def starOdd (P : List (Pt × Pt)) (s : Pt) : Bool :=
  (cand s).all (fun t => colCntL P t.i (height t) % 2 == 1)

/-- Integers `lo, lo+1, …, hi`. -/
def intRange (lo hi : ℤ) : List ℤ := (List.range (hi - lo + 1).toNat).map (fun k => lo + k)

/-- A-points of the box `[x0,x1]×[y0,y1]`. -/
def boxA (x0 x1 y0 y1 : ℤ) : List Pt :=
  ((intRange x0 x1).filter (fun x => x % 2 == 0)).flatMap
    (fun x => ((intRange y0 y1).filter (fun y => y % 2 == 0)).map (fun y => (x, y)))

/-- At most one A-point of the bounding box of `L` has all tiles inside the parity fill. -/
def srcCheck (L : List Pt) : Bool :=
  match L with
  | [] => true
  | p :: _ =>
    ((boxA (L.foldl (fun a q => min a q.1) p.1) (L.foldl (fun a q => max a q.1) p.1)
        (L.foldl (fun a q => min a q.2) p.2) (L.foldl (fun a q => max a q.2) p.2)).filter
      (starOdd (pairsC L))).length ≤ 1

/-! ### Coded points -/

/-- The code of a point with coordinates in `[-32, 31]`. -/
def enc (p : Pt) : ℕ := ((p.1 + 32) * 64 + (p.2 + 32)).toNat

/-- Decoding. -/
def dec (c : ℕ) : Pt := (((c / 64 : ℕ) : ℤ) - 32, ((c % 64 : ℕ) : ℤ) - 32)

/-- The eight unit steps, coded as `64·(dx+1) + (dy+1)`; a step from code `c` goes to
`c + a - 65`. -/
def adds : List ℕ := [129, 130, 66, 2, 1, 0, 64, 128]

/-- The step is diagonal. -/
def diagN (a : ℕ) : Bool := a % 64 != 1 && a / 64 != 1

/-- `x ≡ y (mod 2)`: A- or B-point. -/
def abOK (c : ℕ) : Bool := (c / 64 + c % 64) % 2 == 0

/-- An A-point. -/
def isAN (c : ℕ) : Bool := (c / 64) % 2 == 0 && (c % 64) % 2 == 0

/-- `|a - b|` on `ℕ`. -/
def absd (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Chebyshev distance of codes. -/
def chebN (p q : ℕ) : ℕ := max (absd (p / 64) (q / 64)) (absd (p % 64) (q % 64))

/-- `q` lies in the box of half-width 14 around `s`. -/
def inBox (s q : ℕ) : Bool :=
  s / 64 ≤ q / 64 + 14 && q / 64 ≤ s / 64 + 14 && s % 64 ≤ q % 64 + 14 && q % 64 ≤ s % 64 + 14

/-- Index of the table entry for position `q` and incoming step `a`. -/
def phiIdx (s q a : ℕ) : ℕ :=
  ((q / 64 + 14 - s / 64) * 29 + (q % 64 + 14 - s % 64)) * 9 + ((a / 64) * 3 + a % 64)

/-- The table `T` read at `q, a`: a lower bound on the turns needed to return to `s`; `0`
outside the box. -/
def phiN (T s q a : ℕ) : ℕ := bif inBox s q then (T >>> (4 * phiIdx s q a)) % 16 else 0

/-- One step of the search, in direction `a`.  State: budget `B`, table `T`, fuel, start `s`,
current vertex `c`, previous step `pv`, first step `fd`, visited mask `vis`, the vertices
`path` (most recent first), turns `t` so far (at vertices `1 … m-1`), number `m` of steps. -/
def stepDir (B T : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool)
    (s c pv fd vis : ℕ) (path : List ℕ) (t m a : ℕ) : Bool :=
  bif diagN a && !(abOK c) then true
  else bif m != 0 && !(isAN c) && a == pv then true
  else bif B < t + (bif m != 0 && a != pv then 1 else 0) then true
  else bif c + a - 65 == s then
    (bif m + 1 < 3 then true
     else bif !(isAN s) && a == (bif m == 0 then a else fd) then true
     else bif B < t + (bif m != 0 && a != pv then 1 else 0) +
        (bif a == (bif m == 0 then a else fd) then 0 else 1) then true
     else srcCheck (path.map dec).reverse)
  else bif c + a - 65 < s then true
  else bif Nat.testBit vis (c + a - 65) then true
  else bif B < t + (bif m != 0 && a != pv then 1 else 0) + chebN (c + a - 65) s / 2 then true
  else bif B < t + (bif m != 0 && a != pv then 1 else 0) + phiN T s (c + a - 65) a then true
  else ih s (c + a - 65) a (bif m == 0 then a else fd) (vis ||| (1 <<< (c + a - 65)))
    ((c + a - 65) :: path) (t + (bif m != 0 && a != pv then 1 else 0)) (m + 1)

/-- The search, by recursion on the fuel. -/
def explore (B T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ _ _ _ => false
  | fuel + 1 => fun s c pv fd vis path t m =>
      adds.all (stepDir B T (explore B T fuel) s c pv fd vis path t m)

/-- The certificate check for the table: for every position `q ≠ s` of the box, incoming step
`a` and allowed outgoing step `e`, `φ(q, a) ≤ [e ≠ a] + φ(q + e, e)` (with `φ(s, ·) = 0`). -/
def phiOK (T s : ℕ) : Bool :=
  (List.range 29).all fun i => (List.range 29).all fun j =>
    adds.all fun a => adds.all fun e =>
      bif (s / 64 + i - 14) * 64 + (s % 64 + j - 14) == s then true
      else bif diagN e && !(abOK ((s / 64 + i - 14) * 64 + (s % 64 + j - 14))) then true
      else bif e + a == 130 then true
      else bif e == a && !(isAN ((s / 64 + i - 14) * 64 + (s % 64 + j - 14))) then true
      else decide (phiN T s ((s / 64 + i - 14) * 64 + (s % 64 + j - 14)) a ≤
        (bif e == a then 0 else 1) +
          (bif (s / 64 + i - 14) * 64 + (s % 64 + j - 14) + e - 65 == s then 0
           else phiN T s ((s / 64 + i - 14) * 64 + (s % 64 + j - 14) + e - 65) e))

end UnilluminableRooms
