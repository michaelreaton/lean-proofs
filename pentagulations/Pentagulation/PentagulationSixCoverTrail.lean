import Pentagulation.PentagulationSixCoverForce
import Pentagulation.PentagulationSixCoverRoster

/-!
# The three ordered histories

At every pivot all possible fans are tested. The surviving fan leaves
one child and fixes the degrees on its new boundary arc. Each rotation
is recorded explicitly, starting from the marked outer dart.
-/
namespace Pentagulation.Six.Cover
open LowerProfiles LowerProfiles.PeelingSearch

def shift (p : Profile) (k : ℕ) : Profile :=
  ⟨p.rim.drop k ++ p.rim.take k, p.surplus⟩

def child (p : Profile) (b : ℕ) (l : List ℕ) : Profile :=
  let t := p.rim.tail
  ⟨(t.head! - 2) :: (t.drop 1).take (t.length - 2) ++
    (t[t.length - 1]! - 2) :: l, b⟩

inductive Trail : Profile → Prop
  | tri : Trail ⟨[4,4,4],0⟩
  | peel {p : Profile} (k b : ℕ) (l : List ℕ)
      (bound : k < p.rim.length ∧ 4 ≤ p.rim.length ∧ p.rim.length + p.inside ≤ 15)
      (test : forced (shift p k) b l = true)
      (next : Trail (child (shift p k) b l)) : Trail p

private theorem trail_2323_0 : Trail ⟨[4,6,4,6],0⟩ :=
  .peel 0 0 [] (by decide) (by decide +kernel) Trail.tri

private theorem trail_23324_0 : Trail ⟨[4,6,6,4,8],0⟩ :=
  .peel 0 0 [] (by decide) (by decide +kernel) trail_2323_0

private theorem trail_233325_0 : Trail ⟨[4,6,6,6,4,10],0⟩ :=
  .peel 0 0 [] (by decide) (by decide +kernel) trail_23324_0

private theorem trail_233333_1 : Trail ⟨[4,6,6,6,6,6],1⟩ :=
  .peel 0 0 [10] (by decide) (by decide +kernel) trail_233325_0

private theorem trail_2333334_1 : Trail ⟨[4,6,6,6,6,6,8],1⟩ :=
  .peel 0 1 [] (by decide) (by decide +kernel) trail_233333_1

private theorem trail_3333334_1 : Trail ⟨[6,6,6,6,6,6,8],1⟩ :=
  .peel 0 1 [8] (by decide) (by decide +kernel) trail_2333334_1

private theorem trail_3433334_1 : Trail ⟨[6,8,6,6,6,6,8],1⟩ :=
  .peel 0 1 [8] (by decide) (by decide +kernel) trail_3333334_1

private theorem trail_3443334_1 : Trail ⟨[6,8,8,6,6,6,8],1⟩ :=
  .peel 0 1 [8] (by decide) (by decide +kernel) trail_3433334_1

private theorem trail_3444334_1 : Trail ⟨[6,8,8,8,6,6,8],1⟩ :=
  .peel 0 1 [8] (by decide) (by decide +kernel) trail_3443334_1

private theorem trail_4344443_1 : Trail ⟨[8,6,8,8,8,8,6],1⟩ :=
  .peel 1 1 [8] (by decide) (by decide +kernel) trail_3444334_1

private theorem trail_34444425_1 : Trail ⟨[6,8,8,8,8,8,4,10],1⟩ :=
  .peel 6 1 [] (by decide) (by decide +kernel) trail_4344443_1

private theorem trail_32444444_2 : Trail ⟨[6,4,8,8,8,8,8,8],2⟩ :=
  .peel 1 1 [10] (by decide) (by decide +kernel) trail_34444425_1

theorem trail_c3 : Trail c3 := trail_32444444_2

private theorem trail_33333_0 : Trail ⟨[6,6,6,6,6],0⟩ :=
  .peel 0 0 [8] (by decide) (by decide +kernel) trail_23324_0

private theorem trail_243334_0 : Trail ⟨[4,8,6,6,6,8],0⟩ :=
  .peel 0 0 [] (by decide) (by decide +kernel) trail_33333_0

private theorem trail_334334_0 : Trail ⟨[6,6,8,6,6,8],0⟩ :=
  .peel 0 0 [8] (by decide) (by decide +kernel) trail_243334_0

private theorem trail_343434_0 : Trail ⟨[6,8,6,8,6,8],0⟩ :=
  .peel 0 0 [8] (by decide) (by decide +kernel) trail_334334_0

private theorem trail_344344_0 : Trail ⟨[6,8,8,6,8,8],0⟩ :=
  .peel 0 0 [8] (by decide) (by decide +kernel) trail_343434_0

private theorem trail_2444345_0 : Trail ⟨[4,8,8,8,6,8,10],0⟩ :=
  .peel 0 0 [] (by decide) (by decide +kernel) trail_344344_0

private theorem trail_334444_1 : Trail ⟨[6,6,8,8,8,8],1⟩ :=
  .peel 0 0 [8,10] (by decide) (by decide +kernel) trail_2444345_0

theorem trail_c4 : Trail c4 := trail_334444_1

private theorem trail_344435_0 : Trail ⟨[6,8,8,8,6,10],0⟩ :=
  .peel 0 0 [8] (by decide) (by decide +kernel) trail_344344_0

private theorem trail_424444_1 : Trail ⟨[8,4,8,8,8,8],1⟩ :=
  .peel 1 0 [10] (by decide) (by decide +kernel) trail_344435_0

theorem trail_c5 : Trail c5 := trail_424444_1

end Pentagulation.Six.Cover
