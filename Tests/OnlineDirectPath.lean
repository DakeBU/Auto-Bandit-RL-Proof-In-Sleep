import BanditRLProof.OnlineDirectPath
import Tests.OnlineQuarticRemainder
import Tests.OnlineQuarticWitness

namespace Tests.OnlineDirectPathCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open scoped InnerProductSpace
open Tests.OnlineQuarticRemainderCanary
open Tests.OnlineQuarticWitnessCanary

theorem actual_minimum_value : (1:ℝ)^2/8 + quarticPair 0 1 = -1/4 := by
  rw [direct_prefix_formula]
  norm_num

theorem actual_strict (z : ℝ) (h : z ≠ 1) :
    -1/4 < z^2/8 + quarticPair 0 z := by
  rw [direct_prefix_formula]
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h),sq_nonneg ((z-1)^2)]

theorem initial_legal :
    (0:ℝ) ∈ choices (Set.Icc (-1:ℝ) (5/4)) (fun _ z => z^2/8)
      (fun i z => (quarticPair i z : EReal)) 0 := by
  simpa using direct_pair_play 0 (by decide)

theorem next_legal :
    (1:ℝ) ∈ choices (Set.Icc (-1:ℝ) (5/4)) (fun _ z => z^2/8)
      (fun i z => (quarticPair i z : EReal)) 1 := by
  simpa using direct_pair_play 1 (by decide)

theorem model_minimum_value :
    (8/9:ℝ)^2/8 + quarticFeedback 0 0 * (8/9) + quarticLocal 0 0 / 2 * (0-8/9)^2 = -4/9 := by
  rw [model_prefix_formula]
  norm_num

theorem model_strict (z : ℝ) (h : z ≠ 8/9) :
    -4/9 < z^2/8 + quarticFeedback 0 0 * z + quarticLocal 0 0 / 2 * (0-z)^2 := by
  rw [model_prefix_formula]
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

theorem model_point_loses_actual :
    (1:ℝ)^2/8 + quarticPair 0 1 < (8/9:ℝ)^2/8 + quarticPair 0 (8/9) :=
  different_second_decisions.2.2.1

theorem actual_point_loses_model :
    let M := fun z : ℝ => z^2/8 + quarticFeedback 0 0 * z + quarticLocal 0 0 / 2 * (0-z)^2
    M (8/9) < M 1 :=
  different_second_decisions.2.2.2

end Tests.OnlineDirectPathCanary
