import Pentagulation.PentagulationStripCore

/-!
# Finite connectivity certificates for the strip pieces

A sweep propagates reachability in a bit mask. The soundness argument only
uses that each bit in the adjacency table denotes a genuine edge.
-/

namespace Pentagulation.Strip.Certificate

open Function

def alive (v a b : ℕ) : ℕ :=
  (2^v - 1) &&& ((2^v - 1) ^^^ (2^a ||| 2^b))

theorem alive_bit {v a b : ℕ} (x : Fin v) :
    (alive v a b).testBit x.val = true ↔ x.val ≠ a ∧ x.val ≠ b := by
  simp [alive, x.isLt, Nat.testBit_two_pow, eq_comm (a := a), eq_comm (a := b)]

def root (a b : ℕ) : ℕ :=
  if a != 0 && b != 0 then 0 else if a != 1 && b != 1 then 1 else 2

private theorem root_alive (a b : ℕ) : root a b ≠ a ∧ root a b ≠ b ∧ root a b < 3 := by
  simp only [root, Bool.and_eq_true, bne_iff_ne]
  split <;> try omega
  split <;> omega

def propagate (adj : ℕ → ℕ) (ok : ℕ) (mask i : ℕ) : ℕ :=
  if mask.testBit i then mask ||| (adj i &&& ok) else mask

def sweep (adj : ℕ → ℕ) (v ok mask : ℕ) : ℕ :=
  (List.range v).foldl (propagate adj ok) mask

def check (adj : ℕ → ℕ) (v rounds a b : ℕ) : Bool :=
  let ok := alive v a b
  ((sweep adj v ok)^[rounds]) (2 ^ root a b) == ok

def row (adj : ℕ → ℕ) (v rounds a : ℕ) : Bool :=
  (List.range (v+1)).all (check adj v rounds a)

private theorem check_sound {v : ℕ} (G : SimpleGraph (Fin v)) (hsize : 3 < v)
    (adj : ℕ → ℕ) (sound : ∀ i j : Fin v, (adj i.val).testBit j.val = true → G.Adj i j)
    (rounds a b : ℕ) (hcheck : check adj v rounds a b = true) :
    (G.induce {x : Fin v | x.val ≠ a ∧ x.val ≠ b}).Connected := by
  let A := {x : Fin v // x.val ≠ a ∧ x.val ≠ b}
  let r : A := ⟨⟨root a b, (root_alive a b).2.2.trans (by omega)⟩,
    (root_alive a b).1, (root_alive a b).2.1⟩
  let H := G.induce {x : Fin v | x.val ≠ a ∧ x.val ≠ b}
  let Valid (mask : ℕ) := ∀ x : Fin v, ∀ hx : x.val ≠ a ∧ x.val ≠ b,
    mask.testBit x.val = true → H.Reachable r ⟨x, hx⟩
  let ok := alive v a b
  have extend {i : ℕ} (hi : i < v) {mask : ℕ} (hm : Valid mask)
      (hon : ∀ x : Fin v, mask.testBit x.val = true → x.val ≠ a ∧ x.val ≠ b) :
      Valid (propagate adj ok mask i) ∧
        ∀ x : Fin v, (propagate adj ok mask i).testBit x.val = true → x.val ≠ a ∧ x.val ≠ b := by
    unfold propagate
    split
    · rename_i he
      refine ⟨?_, ?_⟩
      · intro x hx hb
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hb
        rcases hb with h | ⟨h, _⟩
        · exact hm x hx h
        · let j : Fin v := ⟨i, hi⟩
          have hj := hon j he
          exact (hm j hj he).trans (SimpleGraph.Adj.reachable (G := H) (sound j x h))
      · intro x hb
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hb
        exact hb.elim (hon x) (fun h => (alive_bit x).mp h.2)
    · exact ⟨hm, hon⟩
  let Sound (mask : ℕ) := Valid mask ∧
    ∀ x : Fin v, mask.testBit x.val = true → x.val ≠ a ∧ x.val ≠ b
  have fold (is : List ℕ) (h : ∀ i ∈ is, i < v) (mask : ℕ) (hm : Sound mask) :
      Sound (is.foldl (propagate adj ok) mask) := by
    induction is generalizing mask with
    | nil => exact hm
    | cons i is ih =>
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
        (extend (h i (List.mem_cons_self ..)) hm.1 hm.2)
  have sweep_sound (mask : ℕ) (hm : Sound mask) : Sound (sweep adj v ok mask) :=
    fold (List.range v) (fun i hi => List.mem_range.mp hi) _ hm
  have base : Sound (2 ^ root a b) := by
    refine ⟨?_, ?_⟩
    · intro x hx hb
      have he : root a b = x.val := by simpa [Nat.testBit_two_pow] using hb
      have hr : r = (⟨x, hx⟩ : A) := Subtype.ext (Fin.ext he)
      rw [← hr]
    · intro x hb
      have he : root a b = x.val := by simpa [Nat.testBit_two_pow] using hb
      exact he ▸ ⟨(root_alive a b).1, (root_alive a b).2.1⟩
  have iter (k : ℕ) : Sound (((sweep adj v ok)^[k]) (2 ^ root a b)) := by
    induction k with
    | zero => exact base
    | succ k ih => rw [iterate_succ_apply']; exact sweep_sound _ ih
  have hm := (iter rounds).1
  have hfull : ((sweep adj v ok)^[rounds]) (2 ^ root a b) = ok := by
    simpa [check, ok] using hcheck
  rw [hfull] at hm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨r, fun x => hm x.val x.property ((alive_bit x.val).mpr x.property)⟩

private theorem finset_pair {v : ℕ} (rm : Finset (Fin v)) (hrm : rm.card ≤ 2) :
    ∃ a b, a ≤ v ∧ b ≤ v ∧ ∀ x : Fin v, x ∉ rm ↔ x.val ≠ a ∧ x.val ≠ b := by
  classical
  by_cases he : rm = ∅
  · refine ⟨v, v, le_rfl, le_rfl, fun x => ?_⟩
    simp [he, x.isLt.ne]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hc : (rm.erase x).card ≤ 1 := by
    have := Finset.card_erase_add_one hx
    omega
  by_cases he' : rm.erase x = ∅
  · refine ⟨x.val, v, x.isLt.le, le_rfl, fun y => ?_⟩
    rw [← Finset.insert_erase hx, he']
    simp [Fin.ext_iff, y.isLt.ne]
  obtain ⟨y, hy : y ∈ rm.erase x⟩ := Finset.nonempty_iff_ne_empty.mpr he'
  have he'' : (rm.erase x).erase y = ∅ := by
    have := Finset.card_erase_add_one hy
    exact Finset.card_eq_zero.mp (by omega)
  have hfull : insert x (insert y ∅) = rm := by
    rw [← he'', Finset.insert_erase hy, Finset.insert_erase hx]
  refine ⟨x.val, y.val, x.isLt.le, y.isLt.le, fun z => ?_⟩
  simp [← hfull, Fin.ext_iff]

/-- Passing every row of the bit-mask sweep certifies three-connectivity. -/
theorem robust_of_rows {v : ℕ} (G : SimpleGraph (Fin v)) (hsize : 3 < v)
    (adj : ℕ → ℕ) (sound : ∀ i j : Fin v, (adj i.val).testBit j.val = true → G.Adj i j)
    (rounds : ℕ) (rows : ∀ a, a ≤ v → row adj v rounds a = true) : Robust G := by
  refine ⟨by simpa using hsize, ?_⟩
  intro rm hrm
  obtain ⟨a,b,ha,hb,he⟩ := finset_pair rm hrm
  have hcheck : check adj v rounds a b = true :=
    (List.all_eq_true.mp (rows a ha)) b (List.mem_range.mpr (by omega))
  have hc := check_sound G hsize adj sound rounds a b hcheck
  have hset : {x : Fin v | x ∉ rm} = {x : Fin v | x.val ≠ a ∧ x.val ≠ b} := Set.ext he
  rwa [hset]

end Pentagulation.Strip.Certificate
