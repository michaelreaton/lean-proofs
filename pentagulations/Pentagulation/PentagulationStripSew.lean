import Pentagulation.PentagulationStripCore

/-!
# Joining ribbon maps at cubic vertices

Remove a cubic vertex from each map and pair the open ends of its three edges.
The cyclic order at every surviving vertex is inherited from its original map.
-/

namespace Pentagulation.Strip

open Function

/-- The three darts emanating from the vertex at one end of a piece. -/
structure Socket {V D : Type} (R : Ribbon V D) where
  vertex : V
  port : Fin 3 ↪ D
  port_tail : ∀ i, R.tail (port i) = vertex
  complete : ∀ d, R.tail d = vertex → ∃ i, port i = d

namespace Socket

variable {V D W E : Type} {R : Ribbon V D} {T : Ribbon W E}

abbrev LiveVertex (s : Socket R) := {v : V // v ≠ s.vertex}
abbrev LiveDart (s : Socket R) := {d : D // R.tail d ≠ s.vertex}

def tail (s : Socket R) (d : s.LiveDart) : s.LiveVertex := ⟨R.tail d, d.property⟩

def turn (s : Socket R) (d : s.LiveDart) : s.LiveDart :=
  ⟨R.rotate d, fun h => d.property ((R.rotate_tail _).symm.trans h)⟩

@[simp] theorem tail_turn (s : Socket R) (d : s.LiveDart) : s.tail (s.turn d) = s.tail d :=
  Subtype.ext (R.rotate_tail _)

theorem turn_iterate (s : Socket R) (d : s.LiveDart) (k : ℕ) :
    ((s.turn^[k]) d).val = (R.rotate^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg R.rotate ih

/-- The surviving dart which used to point into the socket. -/
def mate (s : Socket R) (i : Fin 3) : s.LiveDart :=
  ⟨R.rev (s.port i), fun h => R.loopless (s.port i) ((s.port_tail i).trans h.symm)⟩

theorem mate_tail_inj (s : Socket R) : Injective fun i => s.tail (s.mate i) := by
  intro i j h
  apply s.port.injective
  exact R.edges (Prod.ext ((s.port_tail i).trans (s.port_tail j).symm) (congrArg Subtype.val h))

noncomputable def portIndex (s : Socket R) (d : D) (h : R.tail d = s.vertex) : Fin 3 :=
  (s.complete d h).choose

@[simp] theorem port_portIndex (s : Socket R) (d : D) (h : R.tail d = s.vertex) :
    s.port (s.portIndex d h) = d := (s.complete d h).choose_spec

@[simp] theorem portIndex_port (s : Socket R) (i : Fin 3) (h : R.tail (s.port i) = s.vertex) :
    s.portIndex (s.port i) h = i := s.port.injective (s.port_portIndex _ _)

/-- A surviving reverse dart, or the port through which the edge used to meet the socket. -/
noncomputable def cut (s : Socket R) (d : s.LiveDart) : s.LiveDart ⊕ Fin 3 :=
  haveI := Classical.decEq V
  if h : R.tail (R.rev d) = s.vertex then .inr (s.portIndex _ h) else .inl ⟨R.rev d, h⟩

@[simp] theorem cut_mate (s : Socket R) (i : Fin 3) : s.cut (s.mate i) = .inr i := by
  have h : R.tail (R.rev (s.mate i).val) = s.vertex := by
    change R.tail (R.rev (R.rev (s.port i))) = s.vertex
    rw [R.rev_rev (s.port i), s.port_tail]
  unfold cut
  rw [dite_eq_left h]
  congr 1
  apply s.port.injective
  rw [s.port_portIndex]
  exact R.rev_rev _

theorem cut_live (s : Socket R) (d : s.LiveDart) (h : R.tail (R.rev d) ≠ s.vertex) :
    s.cut d = .inl ⟨R.rev d, h⟩ := by simp [cut, h]

theorem cut_left_eq (s : Socket R) {d e : s.LiveDart} (h : s.cut d = .inl e) :
    R.rev d = e.val := by
  unfold cut at h
  split at h
  · contradiction
  · exact congrArg Subtype.val (Sum.inl.inj h)

theorem cut_right_eq (s : Socket R) {d : s.LiveDart} {i : Fin 3} (h : s.cut d = .inr i) :
    d = s.mate i := by
  unfold cut at h
  split at h
  · have hi := Sum.inr.inj h
    apply Subtype.ext
    change d.val = R.rev (s.port i)
    rw [← hi, port_portIndex, R.rev_rev]
  · contradiction

theorem cut_cut (s : Socket R) {d e : s.LiveDart} (h : s.cut d = .inl e) :
    s.cut e = .inl d := by
  have he : R.rev e = d.val := by rw [← s.cut_left_eq h, R.rev_rev]
  have hn : R.tail (R.rev e) ≠ s.vertex := he ▸ d.property
  rw [s.cut_live e hn]
  exact congrArg Sum.inl (Subtype.ext he)

variable (s : Socket R) (t : Socket T) (pair : Equiv.Perm (Fin 3))

noncomputable def reverse : s.LiveDart ⊕ t.LiveDart → s.LiveDart ⊕ t.LiveDart
  | .inl d => (s.cut d).elim Sum.inl (fun i => .inr (t.mate (pair i)))
  | .inr d => (t.cut d).elim Sum.inr (fun i => .inl (s.mate (pair.symm i)))

private theorem reverse_involutive : Involutive (s.reverse t pair) := by
  rintro (d | d)
  · cases h : s.cut d with
    | inl e =>
      have he := s.cut_cut h
      simp [reverse, h, he]
    | inr i =>
      have hd := s.cut_right_eq h
      simp [reverse, hd, cut_mate]
  · cases h : t.cut d with
    | inl e =>
      have he := t.cut_cut h
      simp [reverse, h, he]
    | inr i =>
      have hd := t.cut_right_eq h
      simp [reverse, hd, cut_mate]

private theorem reverse_loopless (d : s.LiveDart ⊕ t.LiveDart) :
    Sum.map s.tail t.tail d ≠ Sum.map s.tail t.tail (s.reverse t pair d) := by
  rcases d with d | d
  · cases h : s.cut d with
    | inl e =>
      simp only [reverse, h, Sum.elim_inl, Sum.map_inl, ne_eq, Sum.inl.injEq]
      intro he
      exact R.loopless d (by rw [s.cut_left_eq h]; exact congrArg Subtype.val he)
    | inr i => simp [reverse, h]
  · cases h : t.cut d with
    | inl e =>
      simp only [reverse, h, Sum.elim_inl, Sum.map_inr, ne_eq, Sum.inr.injEq]
      intro he
      exact T.loopless d (by rw [t.cut_left_eq h]; exact congrArg Subtype.val he)
    | inr i => simp [reverse, h]

private theorem reverse_edges :
    Injective (fun d => (Sum.map s.tail t.tail d, Sum.map s.tail t.tail (s.reverse t pair d))) := by
  intro d e h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases d with d | d <;> rcases e with e | e
  · have ht : s.tail d = s.tail e := Sum.inl.inj h1
    cases hd : s.cut d with
    | inl a =>
      cases he : s.cut e with
      | inl b =>
        have hh : s.tail a = s.tail b := by simpa [reverse, hd, he] using h2
        congr 1
        apply Subtype.ext
        apply R.edges
        exact Prod.ext (congrArg Subtype.val ht)
          (by
            change R.tail (R.rev d) = R.tail (R.rev e)
            rw [s.cut_left_eq hd, s.cut_left_eq he]
            exact congrArg Subtype.val hh)
      | inr j => simp [reverse, hd, he] at h2
    | inr i =>
      cases he : s.cut e with
      | inl b => simp [reverse, hd, he] at h2
      | inr j =>
        have hh : t.tail (t.mate (pair i)) = t.tail (t.mate (pair j)) := by
          simpa [reverse, hd, he] using h2
        rw [s.cut_right_eq hd, s.cut_right_eq he, pair.injective (t.mate_tail_inj hh)]
  · contradiction
  · contradiction
  · have ht : t.tail d = t.tail e := Sum.inr.inj h1
    cases hd : t.cut d with
    | inl a =>
      cases he : t.cut e with
      | inl b =>
        have hh : t.tail a = t.tail b := by simpa [reverse, hd, he] using h2
        congr 1
        apply Subtype.ext
        apply T.edges
        exact Prod.ext (congrArg Subtype.val ht)
          (by
            change T.tail (T.rev d) = T.tail (T.rev e)
            rw [t.cut_left_eq hd, t.cut_left_eq he]
            exact congrArg Subtype.val hh)
      | inr j => simp [reverse, hd, he] at h2
    | inr i =>
      cases he : t.cut e with
      | inl b => simp [reverse, hd, he] at h2
      | inr j =>
        have hh : s.tail (s.mate (pair.symm i)) = s.tail (s.mate (pair.symm j)) := by
          simpa [reverse, hd, he] using h2
        rw [t.cut_right_eq hd, t.cut_right_eq he, pair.symm.injective (s.mate_tail_inj hh)]

/-- Join two maps by pairing the ends released by deletion of their sockets. -/
noncomputable def sew : Ribbon (s.LiveVertex ⊕ t.LiveVertex) (s.LiveDart ⊕ t.LiveDart) where
  tail := Sum.map s.tail t.tail
  rev := s.reverse t pair
  rotate := Sum.map s.turn t.turn
  rev_rev := s.reverse_involutive t pair
  loopless := s.reverse_loopless t pair
  edges := s.reverse_edges t pair
  tails := by
    rintro (v | v)
    · obtain ⟨d, hd⟩ := R.tails v.val
      exact ⟨.inl ⟨d, hd ▸ v.property⟩, congrArg Sum.inl (Subtype.ext hd)⟩
    · obtain ⟨d, hd⟩ := T.tails v.val
      exact ⟨.inr ⟨d, hd ▸ v.property⟩, congrArg Sum.inr (Subtype.ext hd)⟩
  rotate_tail := by rintro (d | d) <;> simp
  orbit := by
    intro d e h
    have hl (d : s.LiveDart) (k : ℕ) :
        ((Sum.map s.turn t.turn)^[k]) (.inl d) = .inl ((s.turn^[k]) d) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
    have hr (d : t.LiveDart) (k : ℕ) :
        ((Sum.map s.turn t.turn)^[k]) (.inr d) = .inr ((t.turn^[k]) d) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
    rcases d with d | d <;> rcases e with e | e
    · obtain ⟨k, hk⟩ := R.orbit d e (congrArg Subtype.val (Sum.inl.inj h))
      exact ⟨k, (hl d k).trans (congrArg Sum.inl (Subtype.ext ((s.turn_iterate d k).trans hk)))⟩
    · contradiction
    · contradiction
    · obtain ⟨k, hk⟩ := T.orbit d e (congrArg Subtype.val (Sum.inr.inj h))
      exact ⟨k, (hr d k).trans (congrArg Sum.inr (Subtype.ext ((t.turn_iterate d k).trans hk)))⟩

@[simp] theorem sew_tail_left (d : s.LiveDart) :
    (s.sew t pair).tail (.inl d) = .inl (s.tail d) := rfl

@[simp] theorem sew_tail_right (d : t.LiveDart) :
    (s.sew t pair).tail (.inr d) = .inr (t.tail d) := rfl

theorem sew_step_left (d : s.LiveDart) (h : R.tail (R.rev d) ≠ s.vertex) :
    (s.sew t pair).step (.inl d) =
      .inl ⟨R.step d, fun he => h ((R.tail_step _).symm.trans he)⟩ := by
  change Sum.map s.turn t.turn ((s.cut d).elim Sum.inl (fun i => .inr (t.mate (pair i)))) = _
  rw [s.cut_live d h]
  rfl

theorem sew_step_right (d : t.LiveDart) (h : T.tail (T.rev d) ≠ t.vertex) :
    (s.sew t pair).step (.inr d) =
      .inr ⟨T.step d, fun he => h ((T.tail_step _).symm.trans he)⟩ := by
  change Sum.map s.turn t.turn ((t.cut d).elim Sum.inr (fun i => .inl (s.mate (pair.symm i)))) = _
  rw [t.cut_live d h]
  rfl

@[simp] theorem sew_step_mate_left (i : Fin 3) :
    (s.sew t pair).step (.inl (s.mate i)) = .inr (t.turn (t.mate (pair i))) := by
  change Sum.map s.turn t.turn ((s.cut (s.mate i)).elim Sum.inl _) = _
  rw [s.cut_mate]
  rfl

@[simp] theorem sew_step_mate_right (i : Fin 3) :
    (s.sew t pair).step (.inr (t.mate i)) = .inl (s.turn (s.mate (pair.symm i))) := by
  change Sum.map s.turn t.turn ((t.cut (t.mate i)).elim Sum.inr _) = _
  rw [t.cut_mate]
  rfl

end Socket

end Pentagulation.Strip
