import BanditRLProof.RL.AllocatedError

open MeasureTheory
open scoped ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.AllocatedErrorCanary

theorem one_cell (B : ℝ) (n m : ℕ) (δ : ℝ) :
    finiteRadius B n m (δ / ((1:ℝ)*1)) = finiteRadius B n m δ := by simp

theorem six_cells :
    finiteRadius 6 4 9 (1/12) = 6 * Real.sqrt (2 * Real.log 96 / 9) := by
  norm_num [finiteRadius]

end Tests.AllocatedErrorCanary
