import Peres

/-!
# A bound-entangled two-qutrit state that violates a Bell inequality: proofs

Each theorem of `Challenge` is proved here from the library `Peres`, which makes the same
definitions and develops the proofs.
-/

namespace Peres.Statement

open Game in
/-- **A counterexample to the Peres conjecture.**  A two-qutrit density matrix `ρ`, invariant
under partial transposition, and tests `A`, `B`, `Y` whose statistics have Vértesi–Brunner
score above `265264339939 / 10^15`, so they have no local model; `ρ` is not separable,
and on any number of copies every output of separable operations with postselection, and
every limit of such outputs, has overlap at most `trace / d` with the maximally entangled
state of local dimension `d`. -/
theorem peres_counterexample :
    ∃ (ρ : Op (Q × Q)) (A B : Q → Op Q) (Y : Op Q),
      Density ρ ∧ pt ρ = ρ ∧ Tests A B Y ∧
      (265264339939 : ℝ) / 10^15 < score (experiment A B Y ρ) ∧
      ¬ Local (experiment A B Y ρ) ∧ ¬ Separable ρ ∧
      (∀ n d : ℕ, 0 < d → ∀ σ ∈ attainable (copies n ρ) d, overlap σ ≤ σ.trace.re / d) :=
  _root_.Peres.peres_counterexample

open Game in
/-- A single-round guessing bound for the witness of `peres_counterexample`, for any split of
its statistics into two subnormalised behaviours satisfying the necessary no-signalling
conditions `NS`.  The bound is weak: always guessing "no" already reaches about
0.998439, so it certifies about `2e-4` bits and is not a randomness result. -/
theorem witness_guessing_bound (r s : ℝ) (e f : Data) (hrs : r + s = 1)
    (he : NS r e) (hf : NS s f)
    (hp : e + f = experiment alice bob yes (liftQ Exact.R)) :
    e.2.1 + (s - f.2.1) < 1 - (265264339939 : ℝ) / (2 * 10^15) :=
  _root_.Peres.witness_guessing_bound r s e f hrs he hf hp

open Game in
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
          (∀ x, POVM (M x)) ∧ (∀ y, POVM (L y)) ∧ 1 - ε < quantumWin (copies n ρ) M L :=
  _root_.Peres.amplified_peres

end Peres.Statement
