import FigureEight.FigureEightData
import FigureEight.FigureEightSolve

/-! Kernel check: the radius and contraction inequalities. -/

namespace FigureEight.Data

open FigureEight

theorem final_ok : finalOK cert nr dr = true := by decide +kernel

end FigureEight.Data
