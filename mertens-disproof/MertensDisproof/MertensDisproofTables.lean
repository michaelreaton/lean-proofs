module

public import MertensDisproof.MertensDisproofZetaTM

@[expose] public section

/-!
# Checking the tables used by the zeta enclosure

* `logsChk`: a table of logarithms of primes, checked by exponentiating.
* `bernChk`: a table of `L B_k` for `k = 1 .. M`, checked with the recurrence
  `∑_{k<n} C(n,k) B_k = 0`, together with an upper bound for `betaB M / M!`.
-/

namespace MertensDisproof

open Finset

/-! ### Logarithms -/

def logsChk (D K m : ℕ) (logs : List (ℕ × ℤ × ℕ)) : Bool :=
  decide (0 < D ∧ 0 < K) && logs.all fun x =>
    decide (1 ≤ x.1) && (match logErr D K m x.1 x.2.1 with
      | some e => decide (e ≤ x.2.2)
      | none => false)

theorem logsChk_sound {D K m : ℕ} {logs : List (ℕ × ℤ × ℕ)} (h : logsChk D K m logs = true) :
    ∀ x ∈ logs, LogValid D x := by
  unfold logsChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hD, hK⟩ := of_decide_eq_true h1
  intro x hx
  have hx' := List.all_eq_true.mp h2 x hx
  rw [Bool.and_eq_true] at hx'
  obtain ⟨hp, he⟩ := hx'
  have hp' : 1 ≤ x.1 := of_decide_eq_true hp
  cases hl : logErr D K m x.1 x.2.1 with
  | none => rw [hl] at he; exact absurd he (by simp)
  | some e =>
    rw [hl] at he
    have he' : e ≤ x.2.2 := of_decide_eq_true he
    exact ⟨hp', (logErr_sound hD hK hp' hl).trans (by exact_mod_cast he')⟩

/-! ### Bernoulli numbers

The table holds the integers `L B_k`.  (A table with common denominator `M!` would consist of
multiples of large powers of two, which the kernel handles very slowly.) -/

/-- `s + ∑_j C(n, t + j) x_j`, the binomial coefficient `c` being updated along the way. -/
def dotC (n : ℕ) : ℕ → ℕ → ℤ → List ℤ → ℤ
  | _, _, s, [] => s
  | t, c, s, x :: xs => dotC n (t + 1) (c * (n - t) / (t + 1)) (s + (c : ℤ) * x) xs

/-- `∑_j C(n, t + j) x_j`. -/
noncomputable def csum (n : ℕ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | t, x :: xs => (n.choose t : ℚ) * x + csum n (t + 1) xs

theorem choose_step (n t : ℕ) : n.choose t * (n - t) / (t + 1) = n.choose (t + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos t)

theorem dotC_eq (n : ℕ) (xs : List ℤ) : ∀ (t : ℕ) (s : ℤ),
    ((dotC n t (n.choose t) s xs : ℤ) : ℚ) =
      (s : ℚ) + csum n t (xs.map fun z : ℤ => (z : ℚ)) := by
  induction xs with
  | nil => intro t s; simp [dotC, csum]
  | cons x xs ih =>
    intro t s
    simp only [dotC, List.map_cons, csum]
    rw [choose_step, ih (t + 1)]
    push_cast
    ring

theorem csum_rev (n : ℕ) (f : ℕ → ℚ) (m : ℕ) : ∀ t : ℕ,
    csum n t ((List.range m).reverse.map f) =
      ∑ k ∈ range m, (n.choose (t + m - 1 - k) : ℚ) * f k := by
  induction m with
  | zero => intro t; simp [csum]
  | succ m ih =>
    intro t
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, csum, ih (t + 1), sum_range_succ]
    have e1 : t + (m + 1) - 1 - m = t := by omega
    have e2 : ∑ k ∈ range m, (n.choose (t + 1 + m - 1 - k) : ℚ) * f k =
        ∑ k ∈ range m, (n.choose (t + (m + 1) - 1 - k) : ℚ) * f k :=
      sum_congr rfl fun k _ => by rw [show t + 1 + m - 1 - k = t + (m + 1) - 1 - k by omega]
    rw [e1, e2]; ring

/-- Check the entries one at a time; returns the reversed table. -/
def bernLoop : ℕ → List ℤ → List ℤ → Option (List ℤ)
  | _, acc, [] => some acc
  | m, acc, a :: rest =>
    if dotC (m + 1) 1 (m + 1) 0 (a :: acc) = 0 then bernLoop (m + 1) (a :: acc) rest else none

theorem bernLoop_sound {L : ℚ} : ∀ (rest acc : List ℤ) (m : ℕ) (fin : List ℤ), 1 ≤ m →
    acc.map (fun z : ℤ => (z : ℚ)) = (List.range m).reverse.map (fun k => L * bernoulli k) →
    bernLoop m acc rest = some fin →
    fin.map (fun z : ℤ => (z : ℚ)) =
        (List.range (m + rest.length)).reverse.map (fun k => L * bernoulli k) ∧
      ∀ (i : ℕ) (hi : i < rest.length), ((rest[i] : ℤ) : ℚ) = L * bernoulli (m + i) := by
  intro rest
  induction rest with
  | nil =>
    intro acc m fin _ hacc h
    simp only [bernLoop, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hacc, fun i hi => absurd hi (by simp)⟩
  | cons a rest ih =>
    intro acc m fin hm hacc h
    simp only [bernLoop] at h
    split_ifs at h with hz
    have ha : (a : ℚ) = L * bernoulli m := by
      have h1 := dotC_eq (m + 1) (a :: acc) 1 0
      rw [Nat.choose_one_right, hz, Int.cast_zero, zero_add, List.map_cons, csum, hacc,
        csum_rev, Nat.choose_one_right] at h1
      have h4 := sum_bernoulli (m + 1)
      rw [if_neg (by omega), sum_range_succ, Nat.choose_succ_self_right] at h4
      have e2 : ∑ k ∈ range m, ((m + 1).choose (1 + 1 + m - 1 - k) : ℚ) * (L * bernoulli k) =
          L * ∑ k ∈ range m, ((m + 1).choose k : ℚ) * bernoulli k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m + 1 := (mem_range.mp hk).le.trans (Nat.le_succ m)
        rw [show 1 + 1 + m - 1 - k = m + 1 - k by omega, Nat.choose_symm hk']
        ring
      rw [e2] at h1
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have : ((m + 1 : ℕ) : ℚ) * ((a : ℚ) - L * bernoulli m) = 0 := by
        linear_combination -h1 - L * h4
      have := (mul_eq_zero.mp this).resolve_left hm0
      linarith
    have hacc' : (a :: acc).map (fun z : ℤ => (z : ℚ)) =
        (List.range (m + 1)).reverse.map (fun k => L * bernoulli k) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.map_cons, hacc, ha]
    obtain ⟨g1, g2⟩ := ih (a :: acc) (m + 1) fin (by omega) hacc' h
    refine ⟨?_, ?_⟩
    · have e : m + (a :: rest).length = m + 1 + rest.length := by
        simp only [List.length_cons]; omega
      rw [e]; exact g1
    · intro i hi
      cases i with
      | zero => simpa using ha
      | succ i =>
        have := g2 i (by simpa using hi)
        simp only [List.getElem_cons_succ]
        rw [this]
        congr 2
        omega

/-- The table `as = [L B_1, …, L B_M]` and the bound `bbn / bbd ≥ betaB M / M!`. -/
def bernChk (L M bbn bbd : ℕ) (as : List ℤ) : Bool :=
  decide (0 < L ∧ 0 < bbd ∧ as.length = M) &&
    match bernLoop 1 [(L : ℤ)] as with
    | some fin =>
      decide (dotC M 0 1 0 (fin.map fun z => (z.natAbs : ℤ)) * (bbd : ℤ) ≤
        (L : ℤ) * (M.factorial : ℤ) * (bbn : ℤ))
    | none => false

/-- `(a_m, L m!)` for the entries `a_m = L B_m`. -/
def bsAux : ℕ → ℕ → List ℤ → List (ℤ × ℕ)
  | _, _, [] => []
  | m, f, a :: as => (a, f) :: bsAux (m + 1) (f * (m + 1)) as

/-- The list of `B_m / m!`, `m = 2 .. M`, in the form used by `zetaTM`. -/
def bernBs (L : ℕ) (as : List ℤ) : List (ℤ × ℕ) := bsAux 2 (L * 2) (as.drop 1)

theorem bsAux_length : ∀ (l : List ℤ) (m f : ℕ), (bsAux m f l).length = l.length := by
  intro l
  induction l with
  | nil => intro m f; rfl
  | cons a l ih => intro m f; simp [bsAux, ih]

theorem bernList_of {L : ℕ} (hL : 0 < L) : ∀ (l : List ℤ) (m f : ℕ), f = L * m.factorial →
    (∀ (i : ℕ) (hi : i < l.length), ((l[i] : ℤ) : ℚ) = (L : ℚ) * bernoulli (m + i)) →
    BernList m (bsAux m f l) := by
  intro l
  induction l with
  | nil => intro m f _ _; trivial
  | cons a l ih =>
    intro m f hf h
    refine ⟨?_, ?_, ih (m + 1) _ ?_ fun i hi => ?_⟩
    · rw [hf]; exact Nat.mul_pos hL m.factorial_pos
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at h0
      have h1 := congrArg (fun r : ℚ => (r : ℂ)) h0
      push_cast at h1
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hmc : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      show (a : ℂ) / (f : ℂ) = ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ)
      rw [h1, hf]
      push_cast
      field_simp
    · rw [hf, Nat.factorial_succ]; ring
    · have := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 2
      omega

theorem bernChk_sound {L M bbn bbd : ℕ} {as : List ℤ} (h : bernChk L M bbn bbd as = true) :
    BernList 2 (bernBs L as) ∧ (bernBs L as).length = M - 1 ∧
      betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd := by
  unfold bernChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hL, hbbd, hlen⟩ := of_decide_eq_true h1
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  cases hb : bernLoop 1 [(L : ℤ)] as with
  | none => rw [hb] at h2; exact absurd h2 (by simp)
  | some fin =>
    rw [hb] at h2
    simp only at h2
    have h3 := of_decide_eq_true h2
    have hacc : [(L : ℤ)].map (fun z : ℤ => (z : ℚ)) =
        (List.range 1).reverse.map (fun k => (L : ℚ) * bernoulli k) := by
      simp
    obtain ⟨g1, g2⟩ := bernLoop_sound as [(L : ℤ)] 1 fin le_rfl hacc hb
    refine ⟨?_, ?_, ?_⟩
    · unfold bernBs
      refine bernList_of hL _ 2 _ (by simp [Nat.factorial]) fun i hi => ?_
      have hi' : 1 + i < as.length := by
        rw [List.length_drop] at hi; omega
      rw [List.getElem_drop, g2 (1 + i) hi']
      congr 2
      omega
    · unfold bernBs
      rw [bsAux_length, List.length_drop, hlen]
    · have habs : ∀ z : ℤ, (((z.natAbs : ℤ) : ℤ) : ℚ) = |(z : ℚ)| := fun z => by
        rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
      have hmap : (fin.map fun z => (z.natAbs : ℤ)).map (fun z : ℤ => (z : ℚ)) =
          (List.range (1 + M)).reverse.map (fun k => |(L : ℚ) * bernoulli k|) := by
        rw [List.map_map]
        have : ((fun z : ℤ => (z : ℚ)) ∘ fun z : ℤ => (z.natAbs : ℤ)) =
            (fun r : ℚ => |r|) ∘ (fun z : ℤ => (z : ℚ)) := by
          funext z; exact habs z
        rw [this, ← List.map_map, g1, List.map_map, hlen]
        rfl
      have hH := dotC_eq M (fin.map fun z => (z.natAbs : ℤ)) 0 0
      rw [Nat.choose_zero_right, hmap, csum_rev, Int.cast_zero, zero_add] at hH
      have e : ∑ k ∈ range (1 + M), (M.choose (0 + (1 + M) - 1 - k) : ℚ) * |(L : ℚ) * bernoulli k| =
          (L : ℚ) * ∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ) := by
        rw [mul_sum, add_comm 1 M]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show 0 + (M + 1) - 1 - k = M - k by omega, Nat.choose_symm hk', abs_mul,
          abs_of_pos hLq]
        ring
      rw [e] at hH
      have h3q := (Int.cast_le (R := ℚ)).mpr h3
      simp only [Int.cast_mul, Int.cast_natCast] at h3q
      rw [hH] at h3q
      have hMf : (0 : ℚ) < (M.factorial : ℚ) := by exact_mod_cast M.factorial_pos
      have hbq : (0 : ℚ) < (bbd : ℚ) := by exact_mod_cast hbbd
      have key : (∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ)) / (M.factorial : ℚ) ≤
          (bbn : ℚ) / bbd := by
        rw [div_le_div_iff₀ hMf hbq]
        have : (L : ℚ) * ((∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ)) * bbd) ≤
            (L : ℚ) * ((bbn : ℚ) * (M.factorial : ℚ)) := by linarith
        exact le_of_mul_le_mul_left this hLq
      have key' := (Rat.cast_le (K := ℝ)).mpr key
      unfold betaB
      push_cast at key' ⊢
      exact key'

end MertensDisproof
