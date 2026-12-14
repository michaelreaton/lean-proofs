import Pentagulation.PentagulationSixCoverUnique

/-!
# A single orientation choice for the whole map
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

def twist {D : Type} (A : Frame D) (r : Bool) := if r then A.flip else A
def adjust (r i : Bool) := if r then !i else i

theorem adjust_not (r i : Bool) : adjust r (!i) = !(adjust r i) := by cases r <;> rfl

section
variable {D E F : Type} {A : Frame D} {B : Frame E} {C : Frame F}

def Iso.trans (a : Iso A B) (b : Iso B C) : Iso A C where
  dart := a.dart.trans b.dart
  rev x := (congrArg b.dart (a.rev x)).trans (b.rev _)
  step x := (congrArg b.dart (a.step x)).trans (b.step _)

def Iso.flipBoth (a : Iso A B) : Iso A.flip B.flip where
  dart := a.dart
  rev := a.rev
  step x := B.step.eq_symm_apply.mpr (by rw [← a.step,Frame.flip,Equiv.apply_symm_apply])

end

variable {V D F W E G : Type} [Fintype V] [Fintype D] [Fintype F]
  [Fintype W] [Fintype E] [Fintype G]
  {K : Disk V D F} {J : Disk W E G} {d u : D} {e v : E} {i j r : Bool}

def mirrorIso (K : Disk V D F) : Iso (frame K.mirror) (frame K).flip where
  dart := K.reverse
  rev _ := rfl
  step _ := K.reverse_involutive _

def orientIso (K : Disk V D F) (i : Bool) : Iso (frame (orient K i)) (twist (frame K) i) := by
  cases i
  · exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩
  · exact mirrorIso K

theorem orient_port (K : Disk V D F) (d : D) (i : Bool) :
    (orientIso K i).dart (port K d i) = d := by
  cases i
  · rfl
  · exact K.reverse_involutive _

variable [DecidableEq V] [DecidableEq F] [DecidableEq W] [DecidableEq G]

theorem Profile.match_at (a : Profile K d i) (b : Profile J e j)
    (h : bare (orient K i) (port K d i) = bare (orient J j) (port J e j))
    (hj : j = adjust r i) :
    ∃ f : Iso (frame K) (twist (frame J) r), f.dart d = e := by
  obtain ⟨g,hg⟩ := a.unique b h
  let f := ((Sew.IsoInv (orientIso K i)).trans g).trans (orientIso J j)
  have he : f.dart d = e := by
    change (orientIso J j).dart (g.dart ((orientIso K i).dart.symm d)) = e
    rw [(orientIso K i).dart.symm_apply_eq.mpr (orient_port K d i).symm,hg,orient_port]
  subst j
  cases i <;> cases r
  · exact ⟨f,he⟩
  · exact ⟨f,he⟩
  · exact ⟨f.flipBoth,he⟩
  · exact ⟨f.flipBoth,he⟩

theorem Triangle.three [DecidableEq D] (t : Triangle K d u i) : Three K d := by
  have := K.card_interior_add_boundary
  have := t.empty
  have := t.len
  exact ⟨t.marked.reg,t.marked.rim d (by simp),t.len,by omega,t.surplus⟩

theorem Triangle.order [DecidableEq D] (t : Triangle K d u i) :
    if i then K.next d = u else K.next u = d := by
  have hd := t.marked.rim d (by simp)
  have hu := t.marked.rim u (by simp)
  have h := t.shared
  cases i
  · exact K.face_simple _ _ (((K.face_next _).trans hu).trans hd.symm)
      ((K.facial_step _).trans h.symm)
  · exact K.face_simple _ _ (((K.face_next _).trans hd).trans hu.symm)
      ((K.facial_step _).trans h)

theorem Three.match_at (a : Three K d) (b : Three J e) (r : Bool) :
    ∃ f : Iso (frame K) (twist (frame J) r), f.dart d = e := by
  cases r
  · exact a.iso b
  · have m : Three J.mirror (J.reverse e) := ⟨J.mirror_regular b.reg,
      by change J.face (J.reverse (J.reverse e)) = none; rw [J.reverse_involutive,b.outer],
      J.mirror_boundaryLength.trans b.len,b.order,J.mirror_surplus.trans b.surplus⟩
    obtain ⟨g,hg⟩ := a.iso m
    exact ⟨g.trans (mirrorIso J),(congrArg J.reverse hg).trans (J.reverse_involutive _)⟩

theorem Triangle.iso [DecidableEq D] [DecidableEq E] (a : Triangle K d u i) (b : Triangle J e v j)
    (h : j = adjust r i) :
    ∃ f : Iso (frame K) (twist (frame J) r), f.dart d = e ∧ f.dart u = v := by
  obtain ⟨f,hf⟩ := a.three.match_at b.three r
  refine ⟨f,hf,?_⟩
  subst j
  have ha := a.order
  have hb := b.order
  cases r <;> cases i
  · change K.next u = d at ha
    change J.next v = e at hb
    exact J.next.injective ((f.step u).symm.trans ((congrArg f.dart ha).trans (hf.trans hb.symm)))
  · change K.next d = u at ha
    change J.next e = v at hb
    exact (congrArg f.dart ha.symm).trans ((f.step d).trans ((congrArg J.next hf).trans hb))
  · change K.next u = d at ha
    change J.next e = v at hb
    have he : J.next.symm (f.dart u) = e := (f.step u).symm.trans ((congrArg f.dart ha).trans hf)
    exact (J.next.symm_apply_eq.mp he).trans hb
  · change K.next d = u at ha
    change J.next v = e at hb
    have he : f.dart u = J.next.symm e := (congrArg f.dart ha.symm).trans
      ((f.step d).trans (congrArg J.next.symm hf))
    exact he.trans (J.next.symm_apply_eq.mpr hb.symm)

end Pentagulation.Six.Cover
