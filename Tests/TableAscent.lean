import BanditRLProof.RL.TableAscent
import Tests.TableVector
import Tests.TableDerivative
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TableAscentCanary

open BanditRLProof.PolicyGradient Tests.TableVectorCanary Tests.TableDerivativeCanary

theorem bowl_smooth : gradientSmooth (tableObjective bowl) 2 := by
  refine ⟨bowl_diff, fun x y => ?_⟩
  rw [bowl_vector, bowl_vector, ← smul_sub, norm_smul]
  norm_num

theorem bowl_bound (z : Unit → Unit → ℝ) : bowl z - bowl start ≤ 1 := by
  norm_num [bowl, start]
  nlinarith [sq_nonneg (z () ())]

theorem prefix_at_zero :
    tableMagnitude (tableGradient bowl (gradientTrajectory bowl (1/2) start 0)) = 2 := by
  rw [gradientTrajectory, bowl_table]
  norm_num [tableMagnitude, start]

theorem exact_cutoff :
    ∃ t < 1, tableMagnitude (tableGradient bowl (gradientTrajectory bowl (1/2) start t)) ≤ 2 :=
  tabular_ascent_threshold bowl 2 (by norm_num) bowl_smooth start 1 (by norm_num)
    1 bowl_bound 2 (by norm_num) (by norm_num)

theorem better_next :
    tableMagnitude (tableGradient bowl (gradientTrajectory bowl (1/2) start 1)) = 0 := by
  rw [first_update, bowl_table, smul_zero]
  simp [tableMagnitude]

theorem witness_four :
    ∃ t < 4, tableMagnitude (tableGradient bowl (gradientTrajectory bowl (1/2) start t)) ^ 2 ≤ 1 := by
  have h := tabular_ascent_witness bowl 2 (by norm_num) bowl_smooth start 4 (by norm_num)
    1 bowl_bound
  rw [show (2:ℝ)*2*1/((4:ℕ):ℝ) = 1 by norm_num] at h
  exact h

theorem zero_gap :
    ∃ t < 1, tableMagnitude (tableGradient bowl (gradientTrajectory bowl (1/2) 0 t)) ^ 2 ≤ 0 := by
  have h : ∀ z, bowl z - bowl 0 ≤ 0 := by
    intro z
    simp [bowl, sq_nonneg]
  simpa using tabular_ascent_witness bowl 2 (by norm_num) bowl_smooth 0 1 (by norm_num) 0 h

end Tests.TableAscentCanary
