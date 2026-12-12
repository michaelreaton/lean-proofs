import UnilluminableRooms.UnilluminableRoomsAssemblyBasic

/-!
# Graphs of assemblies: the parity construction

For a finite set `U ⊆ ℤ²` (the grid positions of the sources; the source of `u` is `4u`) we
build modules and connectors:

* the module at `4u`: its eight tiles at `4u` and, at the C-point `4u + d4 j`, the wing in
  sector `wingSec π occ u j` (the wing points to the side `j + 1` or `j + 3`);
* for each grid edge from `u` to `u + d4 j` (`j = 0` east, `j = 1` north) a connector at the
  C-point `4u + 2 d4 j + d4 b`, `b = edgeSide π u j`, of the two tiles at its edge midpoint and
  one "third" tile on the side of the endpoint `w` that is not reserved (`wIsU`).

Here `occ u` is `u ∈ U` and `π` fixes which parity class of grid points turns counterclockwise
(`eps π u`).  The rule is: an edge in direction `d` at `u` points to the side `ε(u) R d`
(`R` the rotation by a quarter turn), a wing along an edge points to its edge's side, a wing in
a direction without edge points to the side `-ε(u) R d`.

Every tile of `T` has exactly one C-vertex `cv t` (its right angle) and lies in sector `sk t`
there.  A C-point is either adjacent to the source of exactly one grid position (a "core"
C-point) or the possible centre of exactly one connector (`owner`).  Membership of a tile in
the construction is decided by its C-vertex alone (`memTest`), which makes it local.
-/

namespace UnilluminableRooms
namespace Assembly

/-! ### C-vertex and sector of a tile -/

/-- The C-vertex (right angle) of a tile. -/
def cv (t : Tile) : Pt :=
  if (t.i + t.j) % 2 = 0 then (if t.upper then (t.i, t.j + 1) else (t.i + 1, t.j))
  else (if t.upper then (t.i + 1, t.j + 1) else (t.i, t.j))

/-- The sector of a tile at its C-vertex. -/
def sk (t : Tile) : Fin 4 :=
  if (t.i + t.j) % 2 = 0 then (if t.upper then 3 else 1) else (if t.upper then 2 else 0)

theorem cv_odd (t : Tile) : ((cv t).1 + (cv t).2) % 2 = 1 := by
  obtain ⟨i, j, u⟩ := t
  unfold cv; cases u <;> simp <;> split_ifs <;> simp <;> omega

theorem secC_cv (t : Tile) : secC (cv t) (sk t) = t := by
  obtain ⟨i, j, u⟩ := t
  unfold cv sk; cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> simp [secC]

theorem cv_secC {c : Pt} (hc : (c.1 + c.2) % 2 = 1) (k : Fin 4) : cv (secC c k) = c := by
  obtain ⟨x, y⟩ := c
  simp only at hc
  fin_cases k <;> simp only [secC, cv] <;> split_ifs <;> simp_all <;> omega

theorem sk_secC {c : Pt} (hc : (c.1 + c.2) % 2 = 1) (k : Fin 4) : sk (secC c k) = k := by
  obtain ⟨x, y⟩ := c
  simp only at hc
  fin_cases k <;> simp only [secC, sk] <;> split_ifs <;> simp_all <;> omega

theorem cv_mem (t : Tile) : cv t ∈ t.verts := by
  rw [← secC_cv t, cv_secC (cv_odd t), mem_secC (cv_odd t)]; exact Or.inl rfl

theorem near_cv {t : Tile} {p : Pt} (h : p ∈ t.verts) :
    |p.1 - (cv t).1| ≤ 1 ∧ |p.2 - (cv t).2| ≤ 1 := by
  have h2 := cv_mem t
  rw [mem_verts_iff'] at h h2
  obtain ⟨i, j, u⟩ := t
  simp only [MemLin] at h h2
  constructor <;> rw [abs_le] <;> constructor <;> omega

theorem tile_eq_of_cv_sk {t t' : Tile} (h1 : cv t = cv t') (h2 : sk t = sk t') : t = t' := by
  rw [← secC_cv t, ← secC_cv t', h1, h2]

/-! ### Shifts -/

/-- Translate a tile by `a` (a translation of `T` when `a.1 + a.2` is even). -/
def shT (t : Tile) (a : Pt) : Tile := ⟨t.i + a.1, t.j + a.2, t.upper⟩

theorem cv_sh (t : Tile) {a : Pt} (ha : (a.1 + a.2) % 2 = 0) : cv (shT t a) = cv t + a := by
  obtain ⟨i, j, u⟩ := t
  obtain ⟨a1, a2⟩ := a
  simp only at ha
  unfold cv shT
  cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;>
    simp [Prod.ext_iff] <;> omega

theorem sk_sh (t : Tile) {a : Pt} (ha : (a.1 + a.2) % 2 = 0) : sk (shT t a) = sk t := by
  obtain ⟨i, j, u⟩ := t
  obtain ⟨a1, a2⟩ := a
  simp only at ha
  unfold sk shT
  cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> simp <;> omega

theorem secP_add (p a : Pt) (k : Fin 8) : secP (p + a) k = shT (secP p k) a := by
  fin_cases k <;> simp [secP, shT] <;> omega

theorem secC_add (p a : Pt) (k : Fin 4) : secC (p + a) k = shT (secC p k) a := by
  fin_cases k <;> simp [secC, shT] <;> omega

/-! ### Owners of C-points -/

/-- What a C-point can carry. -/
inductive Owner
  /-- the C-point `4u + d4 j` next to the source of `u` -/
  | core (u : Pt) (j : Fin 4)
  /-- the centre `4u + 2 d4 j + d4 b` of the connector of the edge from `u` to `u + d4 j`
  (`j = 0` or `j = 1`) on the side `b` -/
  | conn (u : Pt) (j : Fin 4) (b : Fin 4)
  | none
  deriving DecidableEq

/-- The owner of a lattice point, by residues modulo `4`. -/
def owner (c : Pt) : Owner :=
  if c.1 % 4 = 1 ∧ c.2 % 4 = 0 then .core ((c.1 - 1) / 4, c.2 / 4) 0
  else if c.1 % 4 = 3 ∧ c.2 % 4 = 0 then .core ((c.1 + 1) / 4, c.2 / 4) 2
  else if c.1 % 4 = 0 ∧ c.2 % 4 = 1 then .core (c.1 / 4, (c.2 - 1) / 4) 1
  else if c.1 % 4 = 0 ∧ c.2 % 4 = 3 then .core (c.1 / 4, (c.2 + 1) / 4) 3
  else if c.1 % 4 = 2 ∧ c.2 % 4 = 1 then .conn ((c.1 - 2) / 4, (c.2 - 1) / 4) 0 1
  else if c.1 % 4 = 2 ∧ c.2 % 4 = 3 then .conn ((c.1 - 2) / 4, (c.2 + 1) / 4) 0 3
  else if c.1 % 4 = 1 ∧ c.2 % 4 = 2 then .conn ((c.1 - 1) / 4, (c.2 - 2) / 4) 1 0
  else if c.1 % 4 = 3 ∧ c.2 % 4 = 2 then .conn ((c.1 + 1) / 4, (c.2 - 2) / 4) 1 2
  else .none

/-- Scalar multiple of a point. -/
def sc (n : ℤ) (u : Pt) : Pt := (n * u.1, n * u.2)

theorem owner_core (u : Pt) (j : Fin 4) : owner (sc 4 u + d4 j) = .core u j := by
  obtain ⟨x, y⟩ := u
  fin_cases j <;> simp only [sc, d4, owner] <;> simp

/-- The connector centres, in canonical form. -/
def IsConnIdx (j b : Fin 4) : Prop :=
  (j = 0 ∧ (b = 1 ∨ b = 3)) ∨ (j = 1 ∧ (b = 0 ∨ b = 2))

instance (j b : Fin 4) : Decidable (IsConnIdx j b) := by unfold IsConnIdx; infer_instance

theorem owner_conn (u : Pt) {j b : Fin 4} (h : IsConnIdx j b) :
    owner (sc 4 u + sc 2 (d4 j) + d4 b) = .conn u j b := by
  obtain ⟨x, y⟩ := u
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp only [sc, d4, owner] <;> simp

theorem owner_core_iff {c u : Pt} {j : Fin 4} : owner c = .core u j ↔ c = sc 4 u + d4 j := by
  constructor
  · intro h
    obtain ⟨x, y⟩ := c
    unfold owner at h
    split_ifs at h <;> simp only [Owner.core.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [sc, d4, Prod.ext_iff] <;> omega
  · rintro rfl; exact owner_core u j

theorem owner_conn_iff {c u : Pt} {j b : Fin 4} :
    owner c = .conn u j b ↔ IsConnIdx j b ∧ c = sc 4 u + sc 2 (d4 j) + d4 b := by
  constructor
  · intro h
    obtain ⟨x, y⟩ := c
    unfold owner at h
    split_ifs at h <;> simp only [Owner.conn.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> refine ⟨by decide, ?_⟩ <;>
      simp [sc, d4, Prod.ext_iff] <;> omega
  · rintro ⟨h, rfl⟩; exact owner_conn u h

/-! ### The rule -/

/-- The sign of the grid position `u`: `true` turns counterclockwise. -/
def eps (π : Bool) (u : Pt) : Bool := decide ((u.1 + u.2) % 2 = 0) == π

/-- The side of the edge from `u` in direction `j`. -/
def edgeSide (π : Bool) (u : Pt) (j : Fin 4) : Fin 4 := if eps π u then j + 1 else j + 3

/-- The sector of the wing of `u` at `4u + d4 j` (sector `j` points to the side `j + 1`,
sector `j + 3` to the side `j + 3`). -/
def wingSec (π : Bool) (occ : Pt → Bool) (u : Pt) (j : Fin 4) : Fin 4 :=
  if occ (u + d4 j) == eps π u then j else j + 3

/-- For the connector of the edge from `u` to `u + d4 j` on the side `b`: the reserved endpoint
`w` is `u` (rather than `u + d4 j`). -/
def wIsU (π : Bool) (occ : Pt → Bool) (u : Pt) (j b : Fin 4) : Bool :=
  !occ (u + d4 b) && (eps π u || occ (u + d4 j + d4 b))

/-- The sector of the third tile of that connector: at the B-point of the endpoint that is
not `w` (the B-point `c + d4 j` of `u + d4 j` when `w = u`, else `c + d4 (j + 2)`). -/
def thirdSec (π : Bool) (occ : Pt → Bool) (u : Pt) (j b : Fin 4) : Fin 4 :=
  if wIsU π occ u j b then (if j == b + 1 then b else b + 3)
  else (if j + 2 == b + 1 then b else b + 3)

/-- Membership test at a core C-point. -/
def coreTest (π : Bool) (occ : Pt → Bool) (u : Pt) (j k : Fin 4) : Bool :=
  occ u && (k == j + 1 || k == j + 2 || k == wingSec π occ u j)

/-- Membership test at a connector centre. -/
def connTest (π : Bool) (occ : Pt → Bool) (u : Pt) (j b k : Fin 4) : Bool :=
  occ u && occ (u + d4 j) && edgeSide π u j == b &&
    (k == b + 1 || k == b + 2 || k == thirdSec π occ u j b)

/-- Membership of the tile in sector `k` at the C-point `c`. -/
def memCK (π : Bool) (occ : Pt → Bool) (c : Pt) (k : Fin 4) : Bool :=
  match owner c with
  | .core u j => coreTest π occ u j k
  | .conn u j b => connTest π occ u j b k
  | .none => false

/-- Membership of a tile in the construction. -/
def memTest (π : Bool) (occ : Pt → Bool) (t : Tile) : Bool := memCK π occ (cv t) (sk t)

/-! ### The pieces -/

/-- The module at `4u`. -/
def moduleT (π : Bool) (occ : Pt → Bool) (u : Pt) : Finset Tile :=
  Finset.univ.image (secP (sc 4 u)) ∪
    Finset.univ.image fun j : Fin 4 => secC (sc 4 u + d4 j) (wingSec π occ u j)

/-- The centre of the connector of the edge from `u` in direction `j`. -/
def cenT (π : Bool) (u : Pt) (j : Fin 4) : Pt := sc 4 u + sc 2 (d4 j) + d4 (edgeSide π u j)

/-- The connector of the edge from `u` in direction `j`. -/
def connT (π : Bool) (occ : Pt → Bool) (u : Pt) (j : Fin 4) : Finset Tile :=
  {secC (cenT π u j) (edgeSide π u j + 1), secC (cenT π u j) (edgeSide π u j + 2),
    secC (cenT π u j) (thirdSec π occ u j (edgeSide π u j))}

/-- The grid edges of `U`, as (lower or left end, direction east or north). -/
def edgesOf (U : Finset Pt) : Finset (Pt × Fin 4) :=
  (U ×ˢ ({0, 1} : Finset (Fin 4))).filter fun e => e.1 + d4 e.2 ∈ U

/-- The tile set of the construction. -/
def build (π : Bool) (U : Finset Pt) : Finset Tile :=
  U.biUnion (fun u => moduleT π (fun x => decide (x ∈ U)) u) ∪
    (edgesOf U).biUnion (fun e => connT π (fun x => decide (x ∈ U)) e.1 e.2)

end Assembly
end UnilluminableRooms
