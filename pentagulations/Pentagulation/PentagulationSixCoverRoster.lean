import Pentagulation.PentagulationLowerPeelingWitAssembly
import Pentagulation.PentagulationLowerPeelingPlanarBound
/-!
# The finite list of candidate rims

We drop all tags. Search is used here only to reject words, with
the ordered positive histories verified separately.
-/
namespace Pentagulation.Six.Cover
open LowerProfiles

def tails : ℕ → ℕ → List (List ℕ)
  | 0, h => if h = 0 then [[]] else []
  | n+1, h => (List.range (h+1)).flatMap fun i =>
      (tails n (h-i)).map ((2*(4+i)) :: ·)

def rims (p q h m : ℕ) : List (List ℕ) :=
  (List.range m).flatMap fun k => (tails (k+1) h).map (fun l => 2*p :: 2*q :: l)

def c3 : LowerProfiles.Profile := ⟨[6,4,8,8,8,8,8,8],2⟩
def c4 : LowerProfiles.Profile := ⟨[6,6,8,8,8,8],1⟩
def c5 : LowerProfiles.Profile := ⟨[8,4,8,8,8,8],1⟩

def allowed (p : LowerProfiles.Profile) : Bool :=
  p == c3 || p == c4 || p == c5 || !search 16 p.normalize

def checkRow (p q h m s : ℕ) : Bool :=
  (rims p q h m).all (fun w => allowed ⟨w,s⟩)

theorem row33 : checkRow 3 3 0 4 1 = true := by decide +kernel
theorem row42 : checkRow 4 2 0 4 1 = true := by decide +kernel
theorem row32 : checkRow 3 2 1 4 1 = true := by decide +kernel
theorem row7 : checkRow 3 2 0 6 2 = true := by decide +kernel

example : ((rims 3 3 0 4).length, (rims 4 2 0 4).length,
    (rims 3 2 1 4).length, (rims 3 2 0 6).length) = (4,4,10,6) := by decide

end Pentagulation.Six.Cover
