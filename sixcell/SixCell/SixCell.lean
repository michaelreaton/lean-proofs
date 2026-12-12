import SixCell.SixCellInterp
import SixCell.SixCellBasis

/-!
# Universal optimality of the regular 600-cell

The energy inequality of Cohn and Kumar, Theorem 1.2 for the 600-cell,
with a finite-order hypothesis. Following Cohn and Woo, Appendix C, we use
a Newton basis, with a single antipodal node and double interior nodes.
The equality case is proved separately in SixCellRigid.
-/
noncomputable section
namespace SixCell

theorem newton : Pass 15 (fun _ => 1) := by
  have p15 : Pass 0 basis15 := by
    have e : basis15 = fun t => errorFactor t * 1 := by
      funext t
      unfold basis15 errorFactor
      ring
    rw [e]
    intro m k f hf hk
    exact Pass.last (fun t ht => mul_nonneg (factor_nonneg ht.1)
      zero_le_one) (vanishes _) hf hk
  obtain ⟨lo,hi⟩ := gold_bounds
  have p14 : Pass 1 basis14 := by
    apply Pass.step gold (by constructor <;> linarith) base14
    rw [link15]
    exact p15
  have p13 : Pass 2 basis13 := by
    apply Pass.step (1-gold) (by constructor <;> linarith) base13
    rw [link14]
    exact p14
  have p12 : Pass 3 basis12 := by
    apply Pass.step (1) (by constructor <;> linarith) base12
    rw [link13]
    exact p13
  have p11 : Pass 4 basis11 := by
    apply Pass.step (1) (by constructor <;> linarith) base11
    rw [link12]
    exact p12
  have p10 : Pass 5 basis10 := by
    apply Pass.step (0) (by constructor <;> linarith) base10
    rw [link11]
    exact p11
  have p9 : Pass 6 basis9 := by
    apply Pass.step (0) (by constructor <;> linarith) base9
    rw [link10]
    exact p10
  have p8 : Pass 7 basis8 := by
    apply Pass.step gold (by constructor <;> linarith) base8
    rw [link9]
    exact p9
  have p7 : Pass 8 basis7 := by
    apply Pass.step (1-gold) (by constructor <;> linarith) base7
    rw [link8]
    exact p8
  have p6 : Pass 9 basis6 := by
    apply Pass.step (-1) (by constructor <;> linarith) base6
    rw [link7]
    exact p7
  have p5 : Pass 10 basis5 := by
    apply Pass.step (-1) (by constructor <;> linarith) base5
    rw [link6]
    exact p6
  have p4 : Pass 11 basis4 := by
    apply Pass.step (gold-1) (by constructor <;> linarith) base4
    rw [link5]
    exact p5
  have p3 : Pass 12 basis3 := by
    apply Pass.step (-gold) (by constructor <;> linarith) base3
    rw [link4]
    exact p4
  have p2 : Pass 13 basis2 := by
    apply Pass.step (gold-1) (by constructor <;> linarith) base2
    rw [link3]
    exact p3
  have p1 : Pass 14 basis1 := by
    apply Pass.step (-gold) (by constructor <;> linarith) base1
    rw [link2]
    exact p2
  have p0 : Pass 15 basis0 := by
    apply Pass.step (-2) (by constructor <;> linarith) base0
    rw [link1]
    exact p1
  change Pass 15 basis0
  exact @p0

/-- Finite-order strengthening. The first 15 alternating derivative
inequalities on the interior suffice, together with nonnegativity. -/
theorem finite_order_minimum (f : ℝ → ℝ) (hf : Alternating 15 f)
    (x : Cloud) (hx : OnSphere x) : energy f vertices ≤ energy f x :=
  newton.finish hf x hx

/-- The 120 vertices of the regular 600-cell minimize every completely
monotone pair energy on the unit sphere in four dimensions. -/
theorem universal_optimality : UniversalMinimum vertices := by
  refine ⟨vertices_onSphere, fun f hf => finite_order_minimum f ?_⟩
  exact ⟨hf.1, fun k _ r hr =>
    ⟨(hf.2 k r hr).1.continuousAt, (hf.2 k r hr).2⟩,
    fun k _ r hr => (hf.2 k r hr).1⟩

#print axioms universal_optimality
#print axioms finite_order_minimum

end SixCell
