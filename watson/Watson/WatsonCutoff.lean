import Watson.WatsonThreshold

/-!
# The exact partition threshold on the one-wildcard layer

The vertex cover obstruction applies even to overlapping rectangles.
Above it, the parity partition can omit at least one prescribed word.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ}

def complete (d : ℕ) : Edges (Fin (d+1)) (Edge d) where
  lo a := a.1
  hi a := a.1.succAbove a.2
  ne a := (a.1.succAbove_ne a.2).symm

private lemma either_fill {r : Row m d} {e : Col m d} {v : Word m d}
    (hr : extendsRow r v) (he : incident v e) :
    v = fill r (e r.1).1 ∨ v = fill r ((e r.1).1.succAbove (e r.1).2) := by
  have aux : v = fill r (v r.1) := by
    funext i
    by_cases h : i = r.1
    · rw [h,fill_at]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      rw [fill_off,hr j]
  exact (he r.1).imp (fun h => aux.trans (congrArg (fill r) h))
    (fun h => aux.trans (congrArg (fill r) h))

private lemma toggle : ∀ a b : ZMod 2, (a ≠ b ∧ a+1 = b) ∨ (a = b ∧ a+1 ≠ b) := by
  decide +kernel

lemma select (r : Row m d) (e : Col m d) (h : layer m d r e) (b : ZMod 2) :
    ∃! v, extendsRow r v ∧ incident v e ∧ (complete d).parity e v ≠ b := by
  let x := (e r.1).1
  let y := x.succAbove (e r.1).2
  let u := fill r x
  let v := fill r y
  have hu : extendsRow r u ∧ incident u e := fill_good h (Or.inl rfl)
  have hv : extendsRow r v ∧ incident v e := fill_good h (Or.inr rfl)
  have hp : (complete d).parity e v = (complete d).parity e u + 1 :=
    (complete d).step e u v r.1 (common r x y) (fill_at r x) (fill_at r y)
  rcases toggle ((complete d).parity e u) b with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨u,⟨hu.1,hu.2,ha⟩,?_⟩
    rintro w ⟨hw,he,hn⟩
    exact (either_fill hw he).resolve_right fun heq => hn
      ((congrArg ((complete d).parity e) heq).trans (hp.trans hb))
  · refine ⟨v,⟨hv.1,hv.2,hp.symm ▸ hb⟩,?_⟩
    rintro w ⟨hw,he,hn⟩
    exact (either_fill hw he).resolve_left fun heq => hn
      ((congrArg ((complete d).parity e) heq).trans ha)

theorem partition_upper (m d : ℕ) :
    HasBound (layer m d) ((d+1)^(m+1) - 1) := by
  let z : Word m d := fun _ => 0
  refine ⟨{v : Word m d // v ≠ z},inferInstance,fun v r => extendsRow r v.val,
    fun v e => incident v.val e ∧ (complete d).parity e v.val ≠ (complete d).parity e z,
    ?_,fun _ _ _ hr he => legal hr he.1,?_⟩
  · rw [card_subtype_compl (fun v => v = z),card_subtype_eq,card_fun,card_fin,card_fin]
  · intro r e h
    obtain ⟨v,⟨hr,he,hn⟩,hu⟩ := select r e h ((complete d).parity e z)
    exact ⟨⟨v,fun hv => hn (congrArg ((complete d).parity e) hv)⟩,⟨hr,he,hn⟩,
      fun w hw => Subtype.ext (hu w.val hw)⟩

/-- Put n = d+1 and k = m+1. Compressing this layer alone becomes
possible exactly at k = n. The statement concerns the submatrix. -/
theorem partition_cutoff (m d : ℕ) (hd : 2 ≤ d) :
    binaryRank (layer m d) < (m+1) * (d+1)^m ↔ d ≤ m := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨Q,fi,R,C,hc,ho,hu⟩ := rank_attained (layer m d)
    have hl := cover_lower R C hd ho (fun r e he => (hu r e he).exists)
    rw [min_eq_left (show m+1 ≤ d from hlt)] at hl
    exact (not_lt_of_ge (hl.trans hc)) h
  · intro h
    apply lt_of_le_of_lt (rank_le (partition_upper m d))
    have hh : (d+1)^(m+1) ≤ (m+1) * (d+1)^m := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
    exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by decide)) hh

#print axioms partition_cutoff
end Watson.Cover
