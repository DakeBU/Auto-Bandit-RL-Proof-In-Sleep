import BanditRLProof.OnlineQuarticWitness
import Tests.OnlineQuarticRemainder

namespace Tests.OnlineQuarticWitnessCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open scoped InnerProductSpace
open Tests.OnlineQuarticRemainderCanary

theorem lower_at_left :
    quarticPair 0 0 + quarticFeedback 0 0 * (-1) + (7/8)/2 * (-1)^2 ≤ quarticPair 0 (-1) :=
  quartic_origin _ (by norm_num)

theorem lower_at_right :
    quarticPair 0 0 + quarticFeedback 0 0 * (5/4) + (7/8)/2 * (5/4)^2 ≤ quarticPair 0 (5/4) :=
  quartic_origin _ le_rfl

theorem selection_positive (i : ℕ) (x : ℝ) : 0 < quarticLocal i x :=
  (quartic_selected i x).1

theorem selection_moved :
    quarticPair 0 1 + quarticFeedback 0 1 * (5/4-1) +
      quarticLocal 0 1 / 2 * (1-5/4)^2 ≤ quarticPair 0 (5/4) :=
  (quartic_selected 0 1).2 _ (by norm_num [Set.mem_Icc])

theorem bad_reuse :
    ¬ quarticPair 0 1 + quarticFeedback 0 1 * (5/4-1) +
      quarticLocal 0 0 / 2 * (1-5/4)^2 ≤ quarticPair 0 (5/4) :=
  not_le.mpr quartic_not_uniform

theorem actual_remainder_shortfall :
    quarticPair 0 1 + quarticFeedback 0 1 * (5/4-1) +
      quarticLocal 0 0 / 2 * (1-5/4)^2 - quarticPair 0 (5/4) > 0 :=
  sub_pos.mpr quartic_not_uniform

theorem least_achieved :
    (0:ℝ) ∈ (fun z => z^2/8) '' Set.Icc (-1:ℝ) (5/4) :=
  quartic_initial_cost.1

theorem least_bound (z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) (5/4)) :
    0 ≤ z^2/8 := quartic_initial_cost.2 ⟨z,hz,rfl⟩

end Tests.OnlineQuarticWitnessCanary
