import Peres.PeresWitness
import Peres.PeresProtocol
import Peres.PeresClassical
import Peres.PeresQuantum

/-!
# The disproof of the Peres conjecture, with amplification

Vértesi and Brunner (2014), arXiv:1405.4502, disprove the bipartite
Peres conjecture by exhibiting PPT entanglement that violates (4).
The witness here is not their state: it is a rational two-qutrit state,
invariant under partial transposition, from an ansatz of their type and
optimised numerically again. Its score is about 2.6526e-4 and exceeds
0.000265264339939; theirs is about 2.6314e-4. The state is entangled and
undistillable, in the sense that every output of separable operations
with postselection on any number of copies, and every limit of such
outputs, has overlap at most `trace / d` with the maximally entangled
state of local dimension `d`.

`witness_guessing_bound` is a separate remark about the same witness: a
single-round bound, in a coarse no-signalling relaxation, on an adversary's
guess of Bob's binary outcome. The bound is 0.999867 where always guessing
"no" reaches 0.998439, so it certifies about 2e-4 bits and is not a
randomness result.

In the second theorem an arbitrarily small classical success probability
coexists with arbitrarily high quantum success, using copies of that same
state. This is a simultaneous game. Each answer can depend on the player's
entire input string. The threshold proof here uses only finite sums.
-/

noncomputable section
namespace Peres
open Game

theorem peres_counterexample :
    ∃ (ρ : Op (Q × Q)) (A B : Q → Op Q) (Y : Op Q),
      Density ρ ∧ pt ρ = ρ ∧ Tests A B Y ∧
      (265264339939 : ℝ) / 10^15 < score (experiment A B Y ρ) ∧
      ¬ Local (experiment A B Y ρ) ∧ ¬ Separable ρ ∧
      (∀ n d : ℕ, 0 < d → ∀ σ ∈ attainable (copies n ρ) d, overlap σ ≤ σ.trace.re / d) := by
  have hnl : ¬ Local (experiment alice bob yes (liftQ Exact.R)) := by
    intro hl
    linarith [bell hl, witness_score]
  exact ⟨liftQ Exact.R, alice, bob, yes, witness_density, witness_pt,
    witness_tests, witness_score, hnl, fun h => hnl (separable_local witness_tests h),
    no_extraction (by rw [witness_pt]; exact witness_density.1)⟩

/-- A single-round guessing bound for the witness of `peres_counterexample`,
for any split of its statistics into two subnormalised behaviours satisfying
the necessary no-signalling conditions `NS`. The bound is weak (see the file
header). -/
theorem witness_guessing_bound (r s : ℝ) (e f : Data) (hrs : r + s = 1)
    (he : NS r e) (hf : NS s f)
    (hp : e + f = experiment alice bob yes (liftQ Exact.R)) :
    e.2.1 + (s - f.2.1) < 1 - (265264339939 : ℝ) / (2 * 10^15) := by
  linarith [randomness he hf hp, witness_score]

/-- Closed convex hull includes arbitrary shared randomness over response
tables. A deterministic table assigns an answer to every question string. -/
def classicalValues (n : ℕ) : Set ℝ :=
  closedConvexHull ℝ {p | ∃ (A : Vec n Q → Vec n Bool) (B : Vec n Bool → Vec n Q),
    p = classicalWin A B}

/-- Near-perfect separation, for all sufficiently large numbers of copies.
The statement is qualitative: the threshold `N` in the proof grows like
`(2/ε)^(10^9)`. -/
theorem amplified_peres :
    ∃ ρ : Op (Q × Q), Density ρ ∧ pt ρ = ρ ∧ ¬ Separable ρ ∧
      (∀ m d : ℕ, 0 < d → ∀ σ ∈ attainable (copies m ρ) d, overlap σ ≤ σ.trace.re / d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ p ∈ classicalValues n, p < ε) ∧
        Density (copies n ρ) ∧ pt (copies n ρ) = copies n ρ ∧
        ∃ (M : Vec n Q → Vec n Bool → Op (Vec n Q))
          (L : Vec n Bool → Vec n Q → Op (Vec n Q)),
          (∀ x, POVM (M x)) ∧ (∀ y, POVM (L y)) ∧ 1 - ε < quantumWin (copies n ρ) M L := by
  obtain ⟨ρ,A,B,Y,h,hp,t,hs,_,hns,hnd⟩ := peres_counterexample
  refine ⟨ρ, h, hp, hns, hnd, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) = 1000000000 := ⟨1000000000, by norm_num⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (max (10 * (k : ℝ)^2 / (ε/2)^k) (10^11 / ε))
  refine ⟨N, ?_⟩
  intro n hn
  have hu := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  refine ⟨?_, copies_density h, by rw [pt_copies, hp], playA A, playB B Y,
    fun x => tensor_povm (fun i => left A (x i)) (fun i => left_ok t (x i)),
    fun y => tensor_povm (fun i => right B Y (y i)) (fun i => right_ok t (y i)),
    quantum_large h t hs hε (lt_of_le_of_lt (le_max_right _ _) hu)⟩
  have hb : classicalValues n ⊆ Set.Iic (ε/2) := by
    refine closedConvexHull_min ?_ (convex_Iic _) isClosed_Iic
    rintro _ ⟨a,b,rfl⟩
    exact (classical_small a b (half_pos hε) hk (lt_of_le_of_lt (le_max_left _ _) hu)).le
  exact fun _ hmem => lt_of_le_of_lt (hb hmem) (half_lt_self hε)

end Peres
