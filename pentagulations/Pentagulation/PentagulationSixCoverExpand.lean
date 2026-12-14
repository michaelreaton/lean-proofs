import Pentagulation.PentagulationSixCoverSew

/-!
# Restoring the missing darts of the marked face

Opening removes pairs of darts. At a gap of the new outer face, the
original successor was a deleted dart, and the successor of its reverse
is the next retained dart. This rule determines a bijection on the full
dart sets in either orientation. Only the steps *between* deleted darts
remain to be checked. They are forced because each affected original
vertex had just one incoming and one outgoing boundary dart.
-/
namespace Pentagulation.Six.Cover
open Function

variable {D E L R V W : Type} {A : Frame D} {B : Frame L} {C : Frame E} {H : Frame R}

structure Expansion (A : Frame D) (B : Frame L) where
  i : L ↪ D
  gap : L → Prop
  rev : ∀ x, i (B.rev x) = A.rev (i x)
  inv : Involutive A.rev
  stay : ∀ x, ¬gap x → A.step (i x) = i (B.step x)
  jump : ∀ x, gap x → A.step (A.rev (A.step (i x))) = i (B.step x)
  miss : ∀ x, gap x → ∀ y, A.step (i x) ≠ i y
  apart : ∀ x, gap x → ∀ y, gap y → A.step (i x) ≠ A.rev (A.step (i y))
  cover : ∀ d, (∃ x, d = i x) ∨ ∃ x, gap x ∧ (d = A.step (i x) ∨ d = A.rev (A.step (i x)))

namespace Expansion
variable (P : Expansion A B) (Q : Expansion C H)

def out (x : L) := A.step (P.i x)
def back (x : L) := A.rev (P.out x)

theorem back_miss (x : L) (hx : P.gap x) (y : L) : P.back x ≠ P.i y := by
  intro e
  exact P.miss x hx (B.rev y) (by rw [P.rev, ← e, back, P.inv]; rfl)

theorem out_inj : Injective P.out := A.step.injective.comp P.i.injective

theorem reverse_step (x : L) (hx : P.gap x) :
    A.step.symm (P.i (B.step x)) = P.back x :=
  A.step.symm_apply_eq.mpr (P.jump x hx).symm

def flip : Expansion A.flip B.flip where
  i := P.i
  gap x := P.gap (B.step.symm x)
  rev := P.rev
  inv := P.inv
  stay x hx := A.step.symm_apply_eq.mpr (by change P.i x = A.step (P.i (B.step.symm x)); rw [P.stay _ hx, Equiv.apply_symm_apply])
  jump x hx := by
    obtain ⟨x, rfl⟩ := B.step.surjective x
    rw [Equiv.symm_apply_apply] at hx
    change A.step.symm (A.rev (A.step.symm _)) = P.i (B.step.symm _)
    rw [P.reverse_step x hx, back, P.inv, out, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  miss x hx y := by
    obtain ⟨x, rfl⟩ := B.step.surjective x
    rw [Equiv.symm_apply_apply] at hx
    change A.step.symm _ ≠ _
    rw [P.reverse_step _ hx]
    exact P.back_miss _ hx _
  apart x hx y hy := by
    obtain ⟨x, rfl⟩ := B.step.surjective x
    obtain ⟨y, rfl⟩ := B.step.surjective y
    rw [Equiv.symm_apply_apply] at hx hy
    change A.step.symm _ ≠ A.rev (A.step.symm _)
    rw [P.reverse_step _ hx, P.reverse_step _ hy, back, back, P.inv]
    exact (P.apart y hy x hx).symm
  cover d := by
    rcases P.cover d with h | ⟨x, hx, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨B.step x, by rwa [Equiv.symm_apply_apply], ?_⟩
      change d = A.step.symm _ ∨ d = A.rev (A.step.symm _)
      rw [P.reverse_step _ hx, back, P.inv, or_comm]
      exact h

/-- The equations on the three disjoint parts of the dart set. -/
structure Extends (e : Iso B H) (f : D → E) : Prop where
  kept : ∀ x, f (P.i x) = Q.i (e.dart x)
  out : ∀ x, P.gap x → f (P.out x) = Q.out (e.dart x)
  back : ∀ x, P.gap x → f (P.back x) = Q.back (e.dart x)

theorem extend (e : Iso B H) : ∃ f, P.Extends Q e f := by
  have ex (d : D) : ∃ z : E, (∀ x, d = P.i x → z = Q.i (e.dart x)) ∧
      (∀ x, P.gap x → d = P.out x → z = Q.out (e.dart x)) ∧
      (∀ x, P.gap x → d = P.back x → z = Q.back (e.dart x)) := by
    rcases P.cover d with ⟨x, rfl⟩ | ⟨x, hx, rfl | rfl⟩
    · exact ⟨_, fun y h => congrArg (fun j => Q.i (e.dart j)) (P.i.injective h),
        fun y hy h => (P.miss y hy x h.symm).elim, fun y hy h => (P.back_miss y hy x h.symm).elim⟩
    · exact ⟨Q.out (e.dart x), fun y h => (P.miss x hx y h).elim,
        fun y _ h => congrArg (fun j => Q.out (e.dart j)) (P.out_inj h),
        fun y hy h => (P.apart x hx y hy h).elim⟩
    · exact ⟨Q.back (e.dart x), fun y h => (P.back_miss x hx y h).elim,
        fun y hy h => (P.apart y hy x hx h.symm).elim,
        fun y _ h => congrArg (fun j => Q.back (e.dart j)) (P.out_inj (A.rev.injective h))⟩
  choose f hf using ex
  exact ⟨f, fun x => (hf _).1 x rfl, fun x h => (hf _).2.1 x h rfl,
    fun x h => (hf _).2.2 x h rfl⟩

variable {P Q} {e : Iso B H} {f : D → E}

theorem Extends.reverse (u : P.Extends Q e f) (d : D) : f (A.rev d) = C.rev (f d) := by
  rcases P.cover d with ⟨x, rfl⟩ | ⟨x, hx, rfl | rfl⟩
  · rw [← P.rev, u.kept, u.kept, e.rev, Q.rev]
  · exact (u.back x hx).trans (congrArg C.rev (u.out x hx).symm)
  · rw [P.inv]
    change f (P.out x) = C.rev (f (P.back x))
    rw [u.out _ hx, u.back _ hx, Expansion.back, Q.inv]

theorem Extends.surjective (u : P.Extends Q e f)
    (g : ∀ x, P.gap x ↔ Q.gap (e.dart x)) : Surjective f := by
  intro d
  rcases Q.cover d with ⟨y, rfl⟩ | ⟨y, hy, h⟩
  · obtain ⟨x, rfl⟩ := e.dart.surjective y
    exact ⟨_, u.kept x⟩
  · obtain ⟨x, rfl⟩ := e.dart.surjective y
    rcases h with rfl | rfl
    · exact ⟨_, u.out x ((g x).mpr hy)⟩
    · exact ⟨_, u.back x ((g x).mpr hy)⟩

def Exit (P : Expansion A B) (d : D) := ∃ x, P.gap x ∧ d = P.out x
def Entry (P : Expansion A B) (d : D) := ∃ x, P.gap x ∧ d = P.back x

theorem Extends.step (u : P.Extends Q e f) (g : ∀ x, P.gap x ↔ Q.gap (e.dart x))
    (d : D) (h : ¬ P.Exit d) : f (A.step d) = C.step (f d) := by
  rcases P.cover d with ⟨x, rfl⟩ | ⟨x, hx, rfl | rfl⟩
  · by_cases hx : P.gap x
    · exact (u.out x hx).trans (congrArg C.step (u.kept _).symm)
    · rw [P.stay _ hx, u.kept, u.kept, e.step, Q.stay _ (mt (g x).mpr hx)]
  · exact (h ⟨x, hx, rfl⟩).elim
  · change f (A.step (P.back x)) = C.step (f (P.back x))
    rw [u.back x hx, Expansion.back, Expansion.back, Expansion.out, Expansion.out, P.jump _ hx, Q.jump _ ((g x).mp hx), u.kept, e.step]

/-- The full vertex cycle contains at most one deleted pair. -/
structure Sites (P : Expansion A B) (v : D → V) : Prop where
  same : ∀ x, v (A.step x) = v x
  orbit : ∀ x y, v x = v y → ∃ k, (A.step^[k]) x = y
  pair : ∀ d, P.Exit d ↔ P.Entry (A.step d)
  unique : ∀ d t, P.Entry d → P.Entry t → v d = v t → d = t

theorem Extends.complete (u : P.Extends Q e f) (g : ∀ x, P.gap x ↔ Q.gap (e.dart x))
    {v : D → V} {w : E → W} (s : P.Sites v) (t : Q.Sites w) (d : D) :
    f (A.step d) = C.step (f d) := by
  classical
  by_cases hd : P.Exit d
  · have hd' := (s.pair d).mp hd
    have fi : Q.Entry (f (A.step d)) := by
      obtain ⟨x, hx, he⟩ := hd'
      exact ⟨_, (g x).mp hx, he ▸ u.back x hx⟩
    have fo : Q.Exit (f d) := by
      obtain ⟨x, hx, he⟩ := hd
      exact ⟨_, (g x).mp hx, he ▸ u.out x hx⟩
    apply t.unique _ _ fi ((t.pair _).mp fo)
    rw [t.same]
    have path := s.orbit (A.step d) d (s.same d)
    let k := Nat.find path
    have endp : (A.step^[k]) (A.step d) = d := Nat.find_spec path
    have walk (j : ℕ) (hj : j ≤ k) :
        v ((A.step^[j]) (A.step d)) = v d ∧
        w (f (A.step d)) = w (f ((A.step^[j]) (A.step d))) := by
      induction j with
      | zero => exact ⟨s.same _, rfl⟩
      | succ j ih =>
        obtain ⟨hv, hw⟩ := ih (by omega)
        have hno : ¬P.Exit ((A.step^[j]) (A.step d)) := by
          intro he
          have eq := s.unique _ _ ((s.pair _).mp he) hd'
            ((s.same _).trans (hv.trans (s.same _).symm))
          exact Nat.find_min path (show j < k by omega) (A.step.injective eq)
        rw [iterate_succ_apply', s.same, u.step g _ hno, t.same]
        exact ⟨hv, hw⟩
    exact (walk k le_rfl).2.trans (congrArg (w ∘ f) endp)
  · exact u.step g d hd


theorem flip_out (x : L) (h : P.gap x) : P.flip.out (B.step x) = P.back x :=
  P.reverse_step x h

theorem flip_back (x : L) (h : P.gap x) : P.flip.back (B.step x) = P.out x := by
  change A.rev (P.flip.out _) = _
  rw [flip_out _ h, back, P.inv]

theorem flip_exit (d : D) : P.flip.Exit d ↔ P.Entry d := by
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨B.step.symm x, h, by rw [← P.flip_out _ h, Equiv.apply_symm_apply]⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨B.step x, by change P.gap (B.step.symm _); rwa [Equiv.symm_apply_apply],
      (flip_out _ h).symm⟩

theorem flip_entry (d : D) : P.flip.Entry d ↔ P.Exit d := by
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨B.step.symm x, h, by rw [← P.flip_back _ h, Equiv.apply_symm_apply]⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨B.step x, by change P.gap (B.step.symm _); rwa [Equiv.symm_apply_apply],
      (flip_back _ h).symm⟩

theorem Sites.flip {v : D → V} (s : P.Sites v) : P.flip.Sites v where
  same x := by
    change v (A.step.symm x) = _
    exact (s.same (A.step.symm x)).symm.trans (congrArg v (A.step.apply_symm_apply x))
  orbit x y h := by
    obtain ⟨k, hk⟩ := s.orbit y x h.symm
    refine ⟨k, ?_⟩
    change (A.step.symm^[k]) x = y
    rw [← hk]
    exact (LeftInverse.iterate A.step.symm_apply_apply k) y
  pair d := by
    change P.flip.Exit d ↔ P.flip.Entry (A.step.symm d)
    rw [flip_exit, flip_entry, s.pair, Equiv.apply_symm_apply]
  unique d t hd ht h := A.step.injective (s.unique _ _
    ((s.pair _).mp ((flip_entry _).mp hd)) ((s.pair _).mp ((flip_entry _).mp ht))
    ((s.same _).trans (h.trans (s.same _).symm)))

/-- Fill the marked face. Equal finite dart types turn surjectivity into bijectivity. -/
theorem lift [Finite D] {C : Frame D} {Q : Expansion C H} {v : D → V} {w : D → W}
    (s : P.Sites v) (t : Q.Sites w) (e : Iso B H)
    (g : ∀ x, P.gap x ↔ Q.gap (e.dart x)) :
    ∃ u : Iso A C, ∀ x, u.dart (P.i x) = Q.i (e.dart x) := by
  obtain ⟨f, h⟩ := P.extend Q e
  have hs := h.surjective g
  exact ⟨⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
    h.reverse, h.complete g s t⟩, h.kept⟩

end Expansion
end Pentagulation.Six.Cover
