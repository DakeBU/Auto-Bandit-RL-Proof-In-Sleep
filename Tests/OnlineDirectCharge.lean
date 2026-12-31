import BanditRLProof.OnlineDirectCharge
import Tests.OnlineQuarticRemainder
import Tests.OnlineQuarticWitness
import Tests.OnlineDirectPath

namespace Tests.OnlineDirectChargeCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open scoped InnerProductSpace
open Tests.OnlineQuarticRemainderCanary
open Tests.OnlineQuarticWitnessCanary
open Tests.OnlineDirectPathCanary

theorem regret_above_benchmark :
    4/5 < BanditRL.OnlineLearning.comparatorRegret quarticPair Nat.cast 0 2 := by
  rw [direct_pair_regret]
  norm_num

theorem regret_below_one :
    BanditRL.OnlineLearning.comparatorRegret quarticPair Nat.cast 0 2 < 1 := by
  rw [direct_pair_regret]
  norm_num

theorem charge_terms :
    scalarInverseCharge (1/4) (fun i => quarticLocal i i) (fun i => quarticFeedback i i) 2 =
      4/9 + 4/11 := by
  rw [direct_pair_charge]
  norm_num

theorem exact_failure :
    BanditRL.OnlineLearning.comparatorRegret quarticPair Nat.cast 0 2 -
      scalarInverseCharge (1/4) (fun i => quarticLocal i i) (fun i => quarticFeedback i i) 2 =
        53/792 := by
  rw [direct_pair_regret,direct_pair_charge]
  norm_num

theorem failure_on_interval :
    Convex ℝ (Set.Icc (-1:ℝ) (5/4)) ∧
    scalarInverseCharge (1/4) (fun i => quarticLocal i i) (fun i => quarticFeedback i i) 2 <
      BanditRL.OnlineLearning.comparatorRegret quarticPair Nat.cast 0 2 := by
  refine ⟨direct_pair_obstruction.2.2.1,?_⟩
  simpa using direct_pair_obstruction.2.2.2.2.2.2.2

theorem same_comparator_feasible :
    (0:ℝ) ∈ Set.Icc (-1:ℝ) (5/4) := direct_pair_obstruction.2.2.2.1

theorem alternate_second_regret :
    BanditRL.OnlineLearning.comparatorRegret quarticPair
      (fun i => if i = 0 then 0 else 8/9) 0 2 = 62/81 := model_pair_check.2.1

theorem exact_model_slack :
    let x := fun i : ℕ => if i = 0 then (0:ℝ) else 8/9
    scalarInverseCharge (1/4) (fun i => quarticLocal i (x i)) (fun i => quarticFeedback i (x i)) 2 -
      BanditRL.OnlineLearning.comparatorRegret quarticPair x 0 2 = 1/44 := by
  intro x
  dsimp only [x]
  rw [model_pair_check.2.1,model_pair_check.2.2.1]
  norm_num

end Tests.OnlineDirectChargeCanary
