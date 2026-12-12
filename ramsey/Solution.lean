import EuclideanRamsey

/-!
# A spherical colouring avoiding red triples and blue 21-term progressions: proofs

Each theorem of `Challenge` is proved here from the library `EuclideanRamsey`, which makes the same
definitions and develops the proofs.
-/

namespace EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement

open ErdosQuadraticCover in
/-- Explicit two-colouring of every finite-dimensional real Euclidean space.
`true` denotes red. Both progressions have positive length and spacing. -/
theorem nonArrow (n : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin n) → Bool,
      (∀ x v, ‖v‖ = 1 → ∃ k : ℕ, k < 3 ∧ c (x + (k : ℝ) • v) = false) ∧
      (∀ x v, ‖v‖ = Real.sqrt (3/4 : ℝ) →
        ∃ k : ℕ, k < 21 ∧ c (x + (k : ℝ) • v) = true) :=
  _root_.EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.nonArrow n

open ErdosQuadraticCover in
/-- A constructive description of the red set in any real inner-product space. -/
theorem avoids {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Avoids (fun x : E => Red 65 14 (14 * ‖x‖^2)) (3/4) 21 :=
  _root_.EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.avoids

end EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement

namespace EuclideanRamsey.ErdosQuadraticCover.Statement

open scoped InnerProductSpace in
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
omit [InnerProductSpace ℝ E] in
/-- For integer period `p > 0` and width `s ≤ p`, the floor colouring `colour p s R` is red
at `x` exactly when `R‖x‖²` lies in the half-open stripe `Red p s`. -/
theorem colour_true_iff {p s : ℕ} (hp : 0 < p) (hs : s ≤ p) (R : ℝ) (x : E) :
    colour p s R x = true ↔ Red p s (R * ‖x‖^2) :=
  _root_.EuclideanRamsey.ErdosQuadraticCover.colour_true_iff hp hs R x

/-- A checked cover implies a red point in every quadratic sequence of
length M with leading coefficient u, for arbitrary real β and γ. -/
theorem quadratic_hits {p s u : ℚ} {M : ℕ} (hp : 0 < p) (cs : List Cell)
    (hc : Bounds p 0 cs) (hcell : ∀ c ∈ cs, CellOK p s u M c)
    (β γ : ℝ) : ∃ k : ℕ, k < M ∧ Red p s ((u : ℝ) * k^2 + β * k + γ) :=
  _root_.EuclideanRamsey.ErdosQuadraticCover.quadratic_hits hp cs hc hcell β γ

end EuclideanRamsey.ErdosQuadraticCover.Statement
