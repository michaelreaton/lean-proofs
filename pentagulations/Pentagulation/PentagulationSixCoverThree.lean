import Pentagulation.PentagulationSixCoverAfter

/-!
# A rooted triangular disk has a unique dart frame
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G]
  [DecidableEq V] [DecidableEq F] [DecidableEq W] [DecidableEq G]
  {K : Disk V D F} {J : Disk W E G} {d : D} {e : E}

structure Three (K : Disk V D F) (d : D) : Prop where
  reg : K.Regular
  outer : K.face d = none
  len : K.boundaryLength = 3
  order : Fintype.card V = 3
  surplus : K.surplus = 0

namespace Three
variable (t : Three K d)
include t

theorem counts : Fintype.card D = 6 ∧ Fintype.card F = 1 := by
  have := K.euler
  have hs := K.sum_size_add_boundary
  rw [K.sum_size_eq t.reg.2] at hs
  have := t.surplus
  have := t.order
  have := t.len
  omega

theorem bounded {z : D} (h : K.face z = none) : K.face (K.reverse z) ≠ none := by
  intro hr
  have he := K.face_simple _ _ (((K.face_next z).trans h).trans hr.symm) (K.facial_step z)
  exact no_return t.reg t.len.ge (K.reverse z) (by rw [K.reverse_involutive,he])

theorem inner {z : D} (h : K.face z = none) :
    K.next (K.reverse (K.next z)) = K.reverse z := by
  have hf : K.face (K.reverse (K.next z)) = K.face (K.reverse z) := by
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (t.bounded ((K.face_next _).trans h))
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (t.bounded h)
    have := Fintype.card_eq_one_iff.mp t.counts.2
    obtain ⟨c,hc⟩ := this
    rw [ha,hb,hc a,hc b]
  apply K.face_simple _ _ ((K.face_next _).trans hf)
  rw [K.facial_step,K.reverse_involutive,K.facial_step]

omit t in
def walk (K : Disk V D F) (d : D) (i : Fin 3) := (K.next^[i.val]) d

omit t in
def label (K : Disk V D F) (d : D) (x : Bool × Fin 3) :=
  if x.1 then K.reverse (walk K d x.2) else walk K d x.2

theorem outside (i : Fin 3) : K.face (walk K d i) = none := (K.face_iterate ..).trans t.outer

theorem distinct : Function.Injective (walk K d) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hl := t.len
  have eq := K.boundary_tail_inj d t.outer (a₁ := ⟨i.val,by omega⟩)
    (a₂ := ⟨j.val,by omega⟩) (congrArg K.tail h)
  exact Fin.ext (congrArg (@Fin.val K.boundaryLength) eq)

theorem bij : Function.Bijective (label K d) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [t.counts.1]⟩
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp only [label,Bool.false_eq_true,↓reduceIte] at h
  · rw [t.distinct h]
  · exact (t.bounded (t.outside j) (h ▸ t.outside i)).elim
  · exact (t.bounded (t.outside i) (h.symm ▸ t.outside j)).elim
  · rw [t.distinct (K.reverse.injective h)]

noncomputable def enum (t : Three K d) := Equiv.ofBijective _ t.bij

theorem next (i : Fin 3) : K.next (walk K d i) = walk K d (i+1) := by
  have hp := K.boundary_period d t.outer
  rw [t.len] at hp
  fin_cases i
  · rfl
  · rfl
  · exact hp

theorem iso (s : Three J e) : ∃ a : Iso (frame K) (frame J), a.dart d = e := by
  let f := t.enum.symm.trans s.enum
  have lab (x) : f (label K d x) = label J e x := by
    change f (t.enum x) = s.enum x
    simp [f]
  have hu (i : Fin 3) : f (walk K d i) = walk J e i := lab (false,i)
  have hv (i : Fin 3) : f (K.reverse (walk K d i)) = J.reverse (walk J e i) := lab (true,i)
  refine ⟨⟨f,?_,?_⟩,hu 0⟩
  · intro z
    obtain ⟨⟨b,i⟩,rfl⟩ := t.bij.2 z
    change f (K.reverse _) = J.reverse (f _)
    cases b
    · change f (K.reverse (walk K d i)) = J.reverse (f (walk K d i))
      rw [hu,hv]
    · change f (K.reverse (K.reverse (walk K d i))) = J.reverse (f (K.reverse (walk K d i)))
      rw [K.reverse_involutive,hv,J.reverse_involutive,hu]
  · intro z
    obtain ⟨⟨b,i⟩,rfl⟩ := t.bij.2 z
    cases b
    · change f (K.next (walk K d i)) = J.next (f (walk K d i))
      rw [hu,t.next,s.next,hu]
    · change f (K.next (K.reverse (walk K d i))) = J.next (f (K.reverse (walk K d i)))
      obtain ⟨j,rfl⟩ := (Equiv.addRight (1 : Fin 3)).surjective i
      change f (K.next (K.reverse (walk K d (j+1)))) = J.next (f (K.reverse (walk K d (j+1))))
      rw [hv,← t.next,← s.next,t.inner (t.outside j),s.inner (s.outside j),hv]

end Three
end Pentagulation.Six.Cover
