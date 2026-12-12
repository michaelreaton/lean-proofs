import UnilluminableRooms.UnilluminableRoomsSourcesSnakeBase

/-!
# The straight snakes `Γₙ`, `n ≥ 4`: a uniform proof that they have `12 n` sides

Proposition 6.4 of arXiv:2611.13226v1 for the straight snakes, for every `n = m + 4` at once.

Every local question about `Γₙ` (is a tile in the room, is `{p, q}` a boundary edge, is `p` a
corner, an interior point, a lattice point of the room) at a point `p` only involves the tiles at
`p`.  Translating by `Sh m p.1`, a multiple of `4`, maps the tiles at `p` onto the tiles of the
base room `Γ₄` at the translated point (`locEq`), so the answers are those for `Γ₄`, which the
kernel checks once (`UnilluminableRooms/UnilluminableRoomsSourcesSnakeBase.lean`).

The boundary cycle `vN m` of `Γₙ` is the cycle `cBN` of `Γ₄` unrolled: its `k`-th point is the
`muN m k`-th point of `Γ₄`'s cycle shifted by `4 * sgN m k`.  Index arithmetic (`omega`) shows that
it is injective, that consecutive points differ as in `Γ₄` (`step`), and that every boundary
point of `Γₙ` is reached (`exists_index`).  The `n - 1` points where the cycle goes straight are
the indices `7, 14, …, 7(n-1)`, which leaves `13 n - 1 - (n - 1) = 12 n` corners.
-/

namespace UnilluminableRooms
namespace Sources
namespace Snake

open Finset

/-! ### Translating rooms horizontally by an even amount -/

/-- A tile moved by `(s, 0)`. -/
def tsh (s : ℤ) (t : Tile) : Tile := ⟨t.i + s, t.j, t.upper⟩

/-- Moving tiles by `(s, 0)` as an equivalence. -/
def tshE (s : ℤ) : Tile ≃ Tile where
  toFun := tsh s
  invFun := tsh (-s)
  left_inv t := by cases t; simp [tsh]
  right_inv t := by cases t; simp [tsh]

theorem mem_tsh {s : ℤ} (hs : s % 2 = 0) (p : Pt) (t : Tile) :
    p + (s, 0) ∈ (tsh s t).verts ↔ p ∈ t.verts := by
  obtain ⟨x, y⟩ := p
  obtain ⟨i, j, u⟩ := t
  rw [Prod.mk_add_mk, add_zero, mem_verts_iff, mem_verts_iff]
  cases u <;> simp [MemLin, tsh] <;> omega

/-- `R` near `p` is `S` near `p + (s, 0)`. -/
def LocEq (R S : Finset Tile) (s : ℤ) (p : Pt) : Prop :=
  ∀ t : Tile, p ∈ t.verts → (t ∈ R ↔ tsh s t ∈ S)

theorem isA_shift {s : ℤ} (hs : s % 2 = 0) (p : Pt) : IsAPoint (p + (s, 0)) ↔ IsAPoint p := by
  obtain ⟨x, y⟩ := p
  simp only [IsAPoint, Prod.mk_add_mk, add_zero, Int.even_iff]
  omega

section Transfer

variable {R S : Finset Tile} {s : ℤ} {p : Pt} (hs : s % 2 = 0) (h : LocEq R S s p)
include hs h

theorem bdry_transfer (q : Pt) :
    IsBdryEdge R p q ↔ IsBdryEdge S (p + (s, 0)) (q + (s, 0)) := by
  unfold IsBdryEdge
  apply and_congr (by simp)
  refine Iff.trans ?_ (tshE s).existsUnique_congr_right
  apply existsUnique_congr
  intro t
  simp only [tshE, Equiv.coe_fn_mk, mem_tsh hs]
  constructor
  · rintro ⟨ht, hp, hq⟩; exact ⟨(h t hp).1 ht, hp, hq⟩
  · rintro ⟨ht, hp, hq⟩; exact ⟨(h t hp).2 ht, hp, hq⟩

theorem interior_transfer : IsInteriorPt R p ↔ IsInteriorPt S (p + (s, 0)) := by
  unfold IsInteriorPt
  refine Iff.trans ?_ (tshE s).forall_congr_right
  apply forall_congr'
  intro t
  simp only [tshE, Equiv.coe_fn_mk, mem_tsh hs]
  constructor
  · intro ht hp; exact (h t hp).1 (ht hp)
  · intro ht hp; exact (h t hp).2 (ht hp)

theorem inRoom_transfer : InRoom R p ↔ InRoom S (p + (s, 0)) := by
  unfold InRoom
  refine Iff.trans ?_ (tshE s).exists_congr_right
  apply exists_congr
  intro t
  simp only [tshE, Equiv.coe_fn_mk, mem_tsh hs]
  constructor
  · rintro ⟨ht, hp⟩; exact ⟨(h t hp).1 ht, hp⟩
  · rintro ⟨ht, hp⟩; exact ⟨(h t hp).2 ht, hp⟩

theorem corner_transfer : IsCorner R p ↔ IsCorner S (p + (s, 0)) := by
  unfold IsCorner
  have e1 : (∃ q, IsBdryEdge R p q) ↔ ∃ q, IsBdryEdge S (p + (s, 0)) q := by
    refine Iff.trans ?_ (Equiv.addRight ((s, 0) : Pt)).exists_congr_right
    exact exists_congr fun q => bdry_transfer hs h q
  have e2 : (∃ w : Pt, IsBdryEdge R p (p + w) ∧ IsBdryEdge R p (p - w)) ↔
      ∃ w : Pt, IsBdryEdge S (p + (s, 0)) (p + (s, 0) + w) ∧
        IsBdryEdge S (p + (s, 0)) (p + (s, 0) - w) := by
    apply exists_congr
    intro w
    rw [bdry_transfer hs h, bdry_transfer hs h (p - w), add_right_comm p w, sub_add_eq_add_sub]
  rw [e1, e2]

end Transfer

/-! ### `Γ_{m+4}` near any point looks like `Γ₄` -/

/-- The translation taking the column `x` of `Γ_{m+4}` into `Γ₄`. -/
def Sh (m : ℕ) (x : ℤ) : ℤ :=
  if x ≤ 7 then 0 else if x ≤ 4 * (m : ℤ) + 11 then 4 * ((x - 8) / 4) else 4 * (m : ℤ)

theorem Sh_even (m : ℕ) (x : ℤ) : (-Sh m x) % 2 = 0 := by
  unfold Sh; split_ifs <;> omega

theorem locEq (m : ℕ) (p : Pt) : LocEq (Rn (m + 4)) (Rn 4) (-Sh m p.1) p := by
  intro t hp
  rw [mem_Rn (by omega), mem_Rn (by norm_num)]
  obtain ⟨x, y⟩ := p
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff] at hp
  unfold Sh
  split_ifs <;> cases u <;> simp [MemLin, memP, tsh] at hp ⊢ <;> omega

/-! ### The base room `Γ₄` -/

/-- The boundary cycle of `Γ₄`, indexed by `ℕ`. -/
def cBN (μ : ℕ) : Pt := cyc4L.getD μ 0

/-- The boundary cycle of `Γ₄`. -/
def cB : Fin (48 + 3) → Pt := cycF cyc4L 48

theorem R4_eq : Rn 4 = W4.toFinset := by unfold Rn; rw [WL_four]

theorem hcB : IsBdryCycle (Rn 4) cB := by rw [R4_eq]; exact Cert.cycle chk4

theorem cornersB : IsPostSet (Rn 4) ∅ := by rw [R4_eq]; exact Cert.corners chk4

theorem sourcesB : {s | IsSource (Rn 4) s} = {s | s ∈ S4} := by
  rw [R4_eq]; exact Cert.sources chk4

/-- The step of the cycle of `Γ₄` after its `μ`-th point. -/
def dB (μ : ℕ) : Pt := cBN ((μ + 1) % 51) - cBN μ

theorem cB_zone : ∀ μ : Fin 51,
    ((μ.val < 17 ∨ 38 ≤ μ.val) → -2 ≤ (cBN μ).1 ∧ (cBN μ).1 ≤ 7) ∧
    ((17 ≤ μ.val ∧ μ.val < 24) ∨ (32 ≤ μ.val ∧ μ.val < 38) → 8 ≤ (cBN μ).1 ∧ (cBN μ).1 ≤ 11) ∧
    (24 ≤ μ.val ∧ μ.val < 32 → 12 ≤ (cBN μ).1 ∧ (cBN μ).1 ≤ 14) := by
  decide +kernel

theorem seam1 : cBN 17 + (4, 0) = cBN 24 := by decide +kernel
theorem seam2 : cBN 38 + (4, 0) = cBN 32 := by decide +kernel
theorem dseam1 : dB 23 = dB 16 := by decide +kernel
theorem dseam2 : dB 37 = dB 31 := by decide +kernel

theorem dturn : ∀ μ : Fin 51,
    dB μ ≠ dB ((μ.val + 50) % 51) ↔ (μ.val ≠ 7 ∧ μ.val ≠ 14 ∧ μ.val ≠ 21) := by
  decide +kernel

theorem cBN_inj {μ ν : ℕ} (hμ : μ < 51) (hν : ν < 51) (h : cBN μ = cBN ν) : μ = ν := by
  have := hcB.inj (a₁ := ⟨μ, hμ⟩) (a₂ := ⟨ν, hν⟩) h
  simpa using congrArg Fin.val this

theorem cB_succ (j : Fin (48 + 3)) : cB (j + 1) = cBN ((j.val + 1) % 51) := by
  simp [cB, cycF, cBN, Fin.val_add]

/-! ### The unrolled cycle of `Γ_{m+4}` -/

/-- The index in `Γ₄`'s cycle of the `k`-th point of `Γ_{m+4}`'s cycle. -/
def muN (m k : ℕ) : ℕ :=
  if k < 17 then k
  else if k < 7 * m + 24 then 17 + (k - 17) % 7
  else if k < 7 * m + 32 then k - 7 * m
  else if k < 13 * m + 38 then 32 + (k - (7 * m + 32)) % 6
  else k - 13 * m

/-- The shift, in units of `4`, of the `k`-th point of `Γ_{m+4}`'s cycle. -/
def sgN (m k : ℕ) : ℕ :=
  if k < 17 then 0
  else if k < 7 * m + 24 then (k - 17) / 7
  else if k < 7 * m + 32 then m
  else if k < 13 * m + 38 then m - (k - (7 * m + 32)) / 6
  else 0

/-- The `k`-th point of the boundary cycle of `Γ_{m+4}`. -/
def vN (m k : ℕ) : Pt := cBN (muN m k) + (4 * (sgN m k : ℤ), 0)

theorem muN_lt {m k : ℕ} (hk : k < 13 * m + 51) : muN m k < 51 := by
  unfold muN; split_ifs <;> omega

theorem zone_of {m k : ℕ} (hk : k < 13 * m + 51) :
    ((muN m k < 17 ∨ 38 ≤ muN m k) ∧ sgN m k = 0) ∨
    (((17 ≤ muN m k ∧ muN m k < 24) ∨ (32 ≤ muN m k ∧ muN m k < 38)) ∧ sgN m k ≤ m) ∨
    (24 ≤ muN m k ∧ muN m k < 32 ∧ sgN m k = m) := by
  unfold muN sgN; split_ifs <;> omega

/-- The shift of the `k`-th point is the canonical one for its column. -/
theorem sh_v {m k : ℕ} (hk : k < 13 * m + 51) : Sh m (vN m k).1 = 4 * (sgN m k : ℤ) := by
  have z := cB_zone ⟨muN m k, muN_lt hk⟩
  have zz := zone_of hk
  simp only at z
  unfold vN
  simp only [Prod.fst_add]
  generalize (cBN (muN m k)).1 = x at z ⊢
  generalize muN m k = μ at z zz
  generalize sgN m k = σ at zz ⊢
  unfold Sh
  split_ifs <;> omega

theorem mu_sg_inj {m k k' : ℕ} (hk : k < 13 * m + 51) (hk' : k' < 13 * m + 51)
    (h1 : muN m k = muN m k') (h2 : sgN m k = sgN m k') : k = k' := by
  simp only [muN, sgN] at h1 h2; split_ifs at h1 h2 <;> omega

theorem vN_inj {m k k' : ℕ} (hk : k < 13 * m + 51) (hk' : k' < 13 * m + 51)
    (h : vN m k = vN m k') : k = k' := by
  have hs : Sh m (vN m k).1 = Sh m (vN m k').1 := by rw [h]
  rw [sh_v hk, sh_v hk'] at hs
  have h2 : sgN m k = sgN m k' := by omega
  have h1 : cBN (muN m k) = cBN (muN m k') := by
    unfold vN at h; rw [h2] at h; exact add_right_cancel h
  exact mu_sg_inj hk hk' (cBN_inj (muN_lt hk) (muN_lt hk') h1) h2

/-- Every point of `Γ₄`'s cycle, shifted canonically, is a point of `Γ_{m+4}`'s cycle. -/
theorem exists_index {m μ : ℕ} (hμ : μ < 51) {s : ℤ} (hs : s = Sh m ((cBN μ).1 + s)) :
    ∃ k, k < 13 * m + 51 ∧ muN m k = μ ∧ 4 * (sgN m k : ℤ) = s := by
  have z := cB_zone ⟨μ, hμ⟩
  simp only at z
  generalize (cBN μ).1 = x at z hs
  unfold Sh at hs
  rcases (by omega : μ < 17 ∨ (17 ≤ μ ∧ μ < 24) ∨ (24 ≤ μ ∧ μ < 32) ∨ (32 ≤ μ ∧ μ < 38) ∨
    38 ≤ μ) with h | h | h | h | h
  · have hs0 : s = 0 := by split_ifs at hs <;> omega
    refine ⟨μ, by omega, ?_, ?_⟩ <;> simp only [muN, sgN] <;> split_ifs <;> omega
  · have hq : 0 ≤ s / 4 ∧ s % 4 = 0 ∧ s ≤ 4 * m := by split_ifs at hs <;> omega
    obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le hq.1
    refine ⟨17 + 7 * q + (μ - 17), by omega, ?_, ?_⟩ <;> simp only [muN, sgN] <;> split_ifs <;> omega
  · have hs0 : s = 4 * m := by split_ifs at hs <;> omega
    refine ⟨μ + 7 * m, by omega, ?_, ?_⟩ <;> simp only [muN, sgN] <;> split_ifs <;> omega
  · have hq : 0 ≤ s / 4 ∧ s % 4 = 0 ∧ s ≤ 4 * m := by split_ifs at hs <;> omega
    obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le hq.1
    refine ⟨7 * m + 32 + 6 * (m - q) + (μ - 32), by omega, ?_, ?_⟩ <;> simp only [muN, sgN] <;>
      split_ifs <;> omega
  · have hs0 : s = 0 := by split_ifs at hs <;> omega
    refine ⟨μ + 13 * m, by omega, ?_, ?_⟩ <;> simp only [muN, sgN] <;> split_ifs <;> omega

theorem mu_succ {m k : ℕ} (hk : k + 1 < 13 * m + 51) :
    (muN m (k + 1) = muN m k + 1 ∧ sgN m (k + 1) = sgN m k) ∨
    (muN m k = 23 ∧ muN m (k + 1) = 17 ∧ sgN m (k + 1) = sgN m k + 1) ∨
    (muN m k = 37 ∧ muN m (k + 1) = 32 ∧ sgN m k = sgN m (k + 1) + 1) := by
  unfold muN sgN; split_ifs <;> omega

theorem mu_last (m : ℕ) : muN m (13 * m + 50) = 50 ∧ sgN m (13 * m + 50) = 0 := by
  unfold muN sgN; split_ifs <;> omega

theorem mu_zero (m : ℕ) : muN m 0 = 0 ∧ sgN m 0 = 0 := by simp [muN, sgN]

/-- Consecutive points of the cycle of `Γ_{m+4}` differ as in `Γ₄`. -/
theorem step {m k : ℕ} (hk : k < 13 * m + 51) :
    vN m ((k + 1) % (13 * m + 51)) = vN m k + dB (muN m k) := by
  by_cases hl : k + 1 = 13 * m + 51
  · have hk' : k = 13 * m + 50 := by omega
    rw [hl, Nat.mod_self, hk']
    obtain ⟨h1, h2⟩ := mu_last m
    obtain ⟨h3, h4⟩ := mu_zero m
    unfold vN dB
    rw [h1, h2, h3, h4]
    ext <;> simp
  · rw [Nat.mod_eq_of_lt (by omega)]
    rcases mu_succ (m := m) (k := k) (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have hlt := muN_lt (m := m) (k := k + 1) (by omega)
      unfold vN dB
      rw [e1, e2, Nat.mod_eq_of_lt (by omega)]
      abel
    · unfold vN dB
      rw [e0, e1, e2, ← seam1]
      ext <;> simp <;> ring
    · unfold vN dB
      rw [e0, e1, e2, ← seam2]
      ext <;> simp <;> ring

/-- The predecessor index. -/
def pk (m k : ℕ) : ℕ := if k = 0 then 13 * m + 50 else k - 1

theorem pk_lt {m k : ℕ} (hk : k < 13 * m + 51) : pk m k < 13 * m + 51 := by
  unfold pk; split_ifs <;> omega

theorem pk_succ {m k : ℕ} (hk : k < 13 * m + 51) : (pk m k + 1) % (13 * m + 51) = k := by
  unfold pk
  split_ifs with h
  · rw [show 13 * m + 50 + 1 = 13 * m + 51 by omega, Nat.mod_self, h]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pred_dB {m k : ℕ} (hk : k < 13 * m + 51) :
    dB (muN m (pk m k)) = dB ((muN m k + 50) % 51) := by
  unfold pk
  split_ifs with h
  · rw [h, (mu_zero m).1, (mu_last m).1]
  · have hk1 : k - 1 + 1 = k := by omega
    rcases mu_succ (m := m) (k := k - 1) (by omega) with ⟨e1, -⟩ | ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩
    · have hlt := muN_lt (m := m) (k := k - 1) (by omega)
      rw [hk1] at e1
      rw [e1, show (muN m (k - 1) + 1 + 50) % 51 = muN m (k - 1) by omega]
    · rw [hk1] at e1
      rw [e0, e1, dseam1]
    · rw [hk1] at e1
      rw [e0, e1, dseam2]

/-- The cycle points with no turn are those with index `7, 14, …, 7(m+3)`. -/
theorem flat_iff {m k : ℕ} (hk : k < 13 * m + 51) :
    (muN m k ≠ 7 ∧ muN m k ≠ 14 ∧ muN m k ≠ 21) ↔ ¬ (k % 7 = 0 ∧ 7 ≤ k ∧ k ≤ 7 * m + 21) := by
  unfold muN; split_ifs <;> omega

/-! ### The snake `Γ_{m+4}` -/

/-- The boundary cycle of `Γ_{m+4}`. -/
def vF (m : ℕ) : Fin (13 * m + 48 + 3) → Pt := fun k => vN m k.val

theorem vF_succ (m : ℕ) (i : Fin (13 * m + 48 + 3)) :
    vF m (i + 1) = vN m ((i.val + 1) % (13 * m + 51)) := by
  simp [vF, Fin.val_add]

theorem vF_pred (m : ℕ) (i : Fin (13 * m + 48 + 3)) : vF m (i - 1) = vN m (pk m i.val) := by
  have h : (⟨pk m i.val, pk_lt i.2⟩ : Fin (13 * m + 48 + 3)) + 1 = i := by
    ext; rw [Fin.val_add]; simpa using pk_succ i.2
  have h' : i - 1 = ⟨pk m i.val, pk_lt i.2⟩ := (eq_sub_of_add_eq h).symm
  rw [h']
  rfl

theorem edge_succ (m : ℕ) (i : Fin (13 * m + 48 + 3)) :
    IsBdryEdge (Rn (m + 4)) (vF m i) (vF m (i + 1)) := by
  have hk : i.val < 13 * m + 51 := i.2
  have hμ := muN_lt hk
  rw [vF_succ, step hk]
  show IsBdryEdge _ (vN m i.val) (vN m i.val + dB (muN m i.val))
  rw [bdry_transfer (Sh_even m _) (locEq m _)]
  have hs := sh_v hk
  have e1 : vN m i.val + (-Sh m (vN m i.val).1, 0) = cB ⟨muN m i.val, hμ⟩ := by
    rw [hs]; unfold vN; ext <;> simp [cB, cycF, cBN]
  have e2 : vN m i.val + dB (muN m i.val) + (-Sh m (vN m i.val).1, 0) =
      cB (⟨muN m i.val, hμ⟩ + 1) := by
    rw [cB_succ, show vN m i.val + dB (muN m i.val) + (-Sh m (vN m i.val).1, 0) =
      (vN m i.val + (-Sh m (vN m i.val).1, 0)) + dB (muN m i.val) by abel, e1]
    simp [dB, cB, cycF, cBN]
  rw [e1, e2]
  exact hcB.bdry_succ _

theorem cycle_snake (m : ℕ) : IsBdryCycle (Rn (m + 4)) (vF m) where
  inj i j h := Fin.ext (vN_inj i.2 j.2 h)
  bd := by
    intro p q
    constructor
    · intro hpq
      have hT := (bdry_transfer (Sh_even m p.1) (locEq m p) q).1 hpq
      obtain ⟨j, hj⟩ := (hcB.bd _ _).1 hT
      have hcBj : ∀ j : Fin (48 + 3), cB j = cBN j.val := fun _ => rfl
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `p` is the `j`-th point
        rw [hcBj] at h1
        rw [cB_succ] at h2
        have hx : Sh m p.1 = Sh m ((cBN j.val).1 + Sh m p.1) := by rw [h1]; simp
        obtain ⟨k, hk, hμ, hσ⟩ := exists_index j.2 hx
        have hv : vN m k = p := by
          unfold vN; rw [hμ, hσ, h1]; ext <;> simp
        refine ⟨⟨k, hk⟩, Or.inl ⟨hv, ?_⟩⟩
        rw [vF_succ]
        simp only
        rw [step hk, hv, hμ]
        unfold dB
        rw [h2, h1]
        abel
      · -- `p` is the `(j+1)`-th point
        rw [hcBj] at h1
        rw [cB_succ] at h2
        have hx : Sh m p.1 = Sh m ((cBN ((j.val + 1) % 51)).1 + Sh m p.1) := by rw [h2]; simp
        obtain ⟨k, hk, hμ, hσ⟩ := exists_index (Nat.mod_lt _ (by norm_num)) hx
        have hv : vN m k = p := by
          unfold vN; rw [hμ, hσ, h2]; ext <;> simp
        have hpk := pk_lt hk
        have hstep := step hpk
        rw [pk_succ hk, hv, pred_dB hk, hμ,
          show ((j.val + 1) % 51 + 50) % 51 = j.val by have := j.2; omega] at hstep
        refine ⟨⟨pk m k, hpk⟩, Or.inr ⟨?_, ?_⟩⟩
        · show vN m (pk m k) = q
          unfold dB at hstep
          rw [h2, h1] at hstep
          rw [eq_sub_of_add_eq hstep.symm]; abel
        · rw [vF_succ]
          simp only
          rw [pk_succ hk, hv]
    · rintro ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact edge_succ m i
      · exact (edge_succ m i).symm

theorem sources_snake (m : ℕ) : {s | IsSource (Rn (m + 4)) s} =
    ↑((range (m + 4)).image fun j : ℕ => ((4 * j : ℤ), (0 : ℤ))) := by
  ext p
  have e : IsSource (Rn (m + 4)) p ↔ IsSource (Rn 4) (p + (-Sh m p.1, 0)) :=
    and_congr (isA_shift (Sh_even m p.1) p).symm
      (interior_transfer (Sh_even m p.1) (locEq m p))
  rw [Set.mem_ofPred_eq, e]
  have hB := Set.ext_iff.1 sourcesB (p + (-Sh m p.1, 0))
  simp only [Set.mem_ofPred_eq] at hB
  rw [hB]
  obtain ⟨x, y⟩ := p
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk_add_mk, add_zero,
    Prod.mk.injEq, coe_image, coe_range, Set.mem_image, Set.mem_Iio]
  unfold Sh
  constructor
  · intro h
    have hx : 0 ≤ x / 4 := by split_ifs at h <;> omega
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hx
    refine ⟨j, by split_ifs at h <;> omega, by split_ifs at h <;> omega, by
      split_ifs at h <;> omega⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    split_ifs <;> omega

theorem sources_card_snake (m : ℕ) : {s | IsSource (Rn (m + 4)) s}.encard = (m + 4 : ℕ) := by
  rw [sources_snake, Set.encard_coe_eq_coe_finsetCard, card_image_of_injective, card_range]
  intro a b h
  simp only [Prod.mk.injEq] at h
  omega

theorem corners_snake (m : ℕ) : IsPostSet (Rn (m + 4)) ∅ := by
  refine ⟨fun p hp => absurd hp (notMem_empty p), fun p hA hin _ => ?_⟩
  rw [corner_transfer (Sh_even m p.1) (locEq m p)]
  exact cornersB.2 _ (fun h => hA ((isA_shift (Sh_even m p.1) p).1 h))
    ((inRoom_transfer (Sh_even m p.1) (locEq m p)).1 hin) (notMem_empty _)

theorem sides_snake (m : ℕ) : numSides (Rn (m + 4)) = (12 * (m + 4) : ℕ) := by
  rw [(cycle_snake m).numSides_eq]
  have key : ∀ i : Fin (13 * m + 48 + 3),
      (vF m (i + 1) - vF m i ≠ vF m i - vF m (i - 1)) ↔
        ¬ (i.val % 7 = 0 ∧ 7 ≤ i.val ∧ i.val ≤ 7 * m + 21) := by
    intro i
    have hk : i.val < 13 * m + 51 := i.2
    have hμ := muN_lt hk
    rw [vF_succ, vF_pred, step hk]
    show vN m i.val + dB (muN m i.val) - vN m i.val ≠ vN m i.val - vN m (pk m i.val) ↔ _
    have hp := step (pk_lt hk)
    rw [pk_succ hk] at hp
    have e2 : vN m i.val - vN m (pk m i.val) = dB (muN m (pk m i.val)) := by
      rw [hp]; abel
    rw [e2, pred_dB hk, show vN m i.val + dB (muN m i.val) - vN m i.val = dB (muN m i.val) by abel]
    have := dturn ⟨muN m i.val, hμ⟩
    simp only at this
    rw [this, flat_iff hk]
  simp_rw [key]
  have hP : (univ.filter fun i : Fin (13 * m + 48 + 3) =>
      (i.val % 7 = 0 ∧ 7 ≤ i.val ∧ i.val ≤ 7 * m + 21)).card = m + 3 := by
    have e1 : (univ.filter fun i : Fin (13 * m + 48 + 3) =>
        (i.val % 7 = 0 ∧ 7 ≤ i.val ∧ i.val ≤ 7 * m + 21)).map Fin.valEmbedding =
        (range (m + 3)).image fun j => 7 * (j + 1) := by
      ext k
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_image,
        mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : i.val % 7 = 0 ∧ 7 ≤ i.val ∧ i.val ≤ 7 * m + 21 := hi
        exact ⟨i.val / 7 - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨7 * (j + 1), by omega⟩, show 7 * (j + 1) % 7 = 0 ∧ 7 ≤ 7 * (j + 1) ∧
          7 * (j + 1) ≤ 7 * m + 21 by omega, rfl⟩
    rw [← card_map, e1, card_image_of_injective _ (fun a b h => by
      have h' : 7 * (a + 1) = 7 * (b + 1) := h
      omega),
      card_range]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (13 * m + 48 + 3))))
    (p := fun i : Fin (13 * m + 48 + 3) => (i.val % 7 = 0 ∧ 7 ≤ i.val ∧ i.val ≤ 7 * m + 21))
  rw [hP, card_univ, Fintype.card_fin] at hc
  congr 1
  omega

/-! ### Edge-connectedness, for every `n ≥ 2` -/

theorem adj_symm {t u : Tile} (h : TileAdj t u) : TileAdj u t := by
  obtain ⟨hne, p, q, hpq, h1, h2, h3, h4⟩ := h
  exact ⟨fun e => hne e.symm, p, q, hpq, h3, h4, h1, h2⟩

theorem adj_diag (i j : ℤ) : TileAdj ⟨i, j, false⟩ ⟨i, j, true⟩ := by
  refine ⟨by simp, ?_⟩
  by_cases h : (i + j) % 2 = 0
  · refine ⟨(i, j), (i + 1, j + 1), by simp, ?_, ?_, ?_, ?_⟩ <;> rw [mem_verts_iff] <;>
      simp [MemLin] <;> omega
  · refine ⟨(i + 1, j), (i, j + 1), by simp, ?_, ?_, ?_, ?_⟩ <;> rw [mem_verts_iff] <;>
      simp [MemLin] <;> omega

theorem adj_vert (i j j' : ℤ) (h : j' = j + 1) : TileAdj ⟨i, j, true⟩ ⟨i, j', false⟩ := by
  subst h
  refine ⟨by simp, (i, j + 1), (i + 1, j + 1), by simp, ?_, ?_, ?_, ?_⟩ <;> rw [mem_verts_iff] <;>
    simp [MemLin] <;> omega

theorem adj_horiz (i i' j : ℤ) (h : i' = i + 1) (a : Bool) (ha : a = decide ((i + j) % 2 = 1)) :
    TileAdj ⟨i, j, a⟩ ⟨i', j, a⟩ := by
  subst h ha
  refine ⟨by simp, (i + 1, j), (i + 1, j + 1), by simp, ?_, ?_, ?_, ?_⟩ <;> rw [mem_verts_iff] <;>
    by_cases h : (i + j) % 2 = 1 <;> simp [MemLin, h] <;> omega

theorem connected_snake {n : ℕ} (hn : 2 ≤ n) : TilesConnected (Rn n) := by
  let r := fun a b => a ∈ Rn n ∧ b ∈ Rn n ∧ TileAdj a b
  have mem : ∀ t, memP n t → t ∈ Rn n := fun t h => (mem_Rn hn).2 h
  have step' : ∀ {a b : Tile}, Relation.ReflTransGen r ⟨0, 0, false⟩ a → memP n a → memP n b →
      TileAdj a b → Relation.ReflTransGen r ⟨0, 0, false⟩ b :=
    fun h ha hb hab => h.tail ⟨mem _ ha, mem _ hb, hab⟩
  have both : ∀ c : ℤ, memP n ⟨c, 0, false⟩ → memP n ⟨c, 0, true⟩ → ∀ a,
      Relation.ReflTransGen r ⟨0, 0, false⟩ ⟨c, 0, a⟩ →
        ∀ u, Relation.ReflTransGen r ⟨0, 0, false⟩ ⟨c, 0, u⟩ := by
    intro c hf ht a ha u
    cases a <;> cases u
    · exact ha
    · exact step' ha hf ht (adj_diag c 0)
    · exact step' ha ht hf (adj_symm (adj_diag c 0))
    · exact ha
  have strip : ∀ k : ℕ, (k : ℤ) ≤ 4 * n - 4 → ∀ u,
      Relation.ReflTransGen r ⟨0, 0, false⟩ ⟨k, 0, u⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact both 0 (by simp [memP] <;> omega) (by simp [memP] <;> omega) false
        Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have h1 := step' (ih (by omega) (decide (((k : ℤ) + 0) % 2 = 1)))
        (by cases decide (((k : ℤ) + 0) % 2 = 1) <;> simp [memP] <;> omega)
        (by cases decide (((k : ℤ) + 0) % 2 = 1) <;> simp [memP] <;> push_cast <;> omega)
        (adj_horiz (k : ℤ) ((k + 1 : ℕ) : ℤ) 0 (by push_cast; ring) _ rfl)
      exact both _ (by simp [memP] <;> omega) (by simp [memP] <;> omega) _ h1
  have col : ∀ i : ℤ, -1 ≤ i → i ≤ 4 * n - 4 → ∀ u,
      Relation.ReflTransGen r ⟨0, 0, false⟩ ⟨i, 0, u⟩ := by
    intro i h1 h2 u
    rcases (by omega : i = -1 ∨ 0 ≤ i) with rfl | h
    · have h0 := strip 0 (by omega) true
      have hm := step' h0 (by simp [memP] <;> omega) (by simp [memP] <;> omega)
        (adj_symm (adj_horiz (-1) 0 0 (by norm_num) true (by decide)))
      exact both _ (by simp [memP] <;> omega) (by simp [memP] <;> omega) _ hm u
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact strip k h2 u
  have rowm1 : ∀ i : ℤ, (i % 4 = 0 ∨ i % 4 = 3) → -1 ≤ i → i ≤ 4 * n - 4 → ∀ u,
      Relation.ReflTransGen r ⟨0, 0, false⟩ ⟨i, -1, u⟩ := by
    intro i h0 h1 h2 u
    have ht := step' (col i h1 h2 false) (by simp [memP] <;> omega) (by simp [memP] <;> omega)
      (adj_symm (adj_vert i (-1) 0 (by norm_num)))
    cases u
    · exact step' ht (by simp [memP] <;> omega) (by simp [memP] <;> omega) (adj_symm (adj_diag i (-1)))
    · exact ht
  have reach : ∀ t ∈ Rn n, Relation.ReflTransGen r ⟨0, 0, false⟩ t := by
    intro t ht
    rw [mem_Rn hn] at ht
    obtain ⟨i, j, u⟩ := t
    have ht' := ht
    unfold memP at ht
    simp only at ht
    rcases ht with ⟨rfl, rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, h0, h1, h2⟩ | ⟨rfl, rfl, hi⟩
    · exact step' (col i (by omega) (by omega) true) (by simp [memP] <;> omega) ht'
        (adj_vert i 0 1 (by norm_num))
    · rcases hi with ⟨h1, h2⟩ | ⟨rfl, rfl | rfl⟩
      · exact col i h1 h2 u
      · exact step' (col (-1) (by omega) (by omega) false) (by simp [memP] <;> omega) ht'
          (adj_symm (adj_horiz (-2) (-1) 0 (by norm_num) false (by decide)))
      · exact step' (col (4 * n - 4) (by omega) (by omega) false) (by simp [memP] <;> omega) ht'
          (adj_horiz (4 * n - 4) (4 * n - 3) 0 (by ring) false (by simp; omega))
    · exact rowm1 i h0 h1 h2 u
    · rcases hi with ⟨h0, h1, h2⟩ | rfl
      · exact step' (rowm1 i (Or.inl h0) (by omega) h2 false) (by simp [memP] <;> omega) ht'
          (adj_symm (adj_vert i (-2) (-1) (by norm_num)))
      · exact step' (rowm1 (-1) (Or.inr (by norm_num)) (by omega) (by omega) false)
          (by simp [memP] <;> omega) ht' (adj_symm (adj_vert (-1) (-2) (-1) (by norm_num)))
  have hsymm : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc', hadj⟩ := hbc
      exact Relation.ReflTransGen.head ⟨hc', hb, adj_symm hadj⟩ ih
  intro t ht u hu
  exact (hsymm _ _ (reach t ht)).trans (reach u hu)

/-- **Proposition 6.4 for the straight snakes `Γₙ`, `n ≥ 4`.** -/
theorem snake_room (m : ℕ) : IsRoomOnT (Rn (m + 4)) ∧ IsPostSet (Rn (m + 4)) ∅ ∧
    {s | IsSource (Rn (m + 4)) s}.encard = (m + 4 : ℕ) ∧
    numSides (Rn (m + 4)) = (12 * (m + 4) : ℕ) :=
  ⟨⟨⟨⟨0, 0, false⟩, (mem_Rn (by omega)).2 (by simp [memP] <;> omega)⟩, connected_snake (by omega),
    ⟨13 * m + 48, vF m, (cycle_snake m).inj, (cycle_snake m).bd⟩⟩,
    corners_snake m, sources_card_snake m, sides_snake m⟩

end Snake
end Sources
end UnilluminableRooms
