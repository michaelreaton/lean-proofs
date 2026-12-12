module

public import Mathlib

@[expose] public section

/-! # The Mertens function on real arguments, as used by the explicit bound -/

namespace MertensDisproof.MertensLocated

open Complex

noncomputable section

/-- The summatory Möbius function on real arguments. -/
def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n

end

end MertensDisproof.MertensLocated
