import BanditRLProof.RL.BarrierRate
import Tests.BarrierReturnCeiling
import Tests.BarrierPrefix
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierRateCanary

open BanditRLProof.PolicyGradient Tests.BarrierReturnCeilingCanary Tests.BarrierPrefixCanary

theorem budget_at_one : barrierBudget 0 1 1 1 1 = 320 := by norm_num [barrierBudget]

theorem budget_at_two : barrierBudget 0 2 1 1 1 = 80 := by norm_num [barrierBudget]

theorem empty_excluded : ¬ barrierBudget 0 1 1 1 1 ≤ ((0:ℕ):ℝ) := by
  intro h
  exact Nat.lt_irrefl 0 (barrier_budget_nonempty 0 1 1 1 1 zero_lt_one zero_lt_one
    le_rfl zero_lt_one zero_lt_one 0 h)

theorem shifted_prefix (σ : Kernel Unit Unit) [IsMarkovKernel σ]
    (ho : stateValue onlyState σ freeReward 0 = topV onlyState freeReward 0) :
    ∃ ht : 0 < (320:ℕ), (range 320).inf' (nonempty_range_iff.mpr ht.ne')
      (fun t => primalCost startLaw (topV onlyState freeReward 0) -
        baseValue (gradientTrajectory (barrierObjective baseValue (barrierWeight 0 1 1))
          (1/1) shiftedStart t)) ≤ 1 := by
  have h := corollary_10_5 onlyState startLaw 0 le_rfl zero_lt_one freeReward free_range
    startLaw σ ho (fun u hz => False.elim ((full_unit u).ne' hz)) shiftedStart (only_uniform _)
    1 1 zero_lt_one zero_lt_one 320
  rw [unit_mismatch σ] at h
  exact h (flat_smooth _) (by norm_num [barrierWeight]) (by norm_num [barrierBudget])

theorem full_support_run :
    ∃ ht : 0 < (80:ℕ), (range 80).inf' (nonempty_range_iff.mpr ht.ne')
      (fun t => primalCost startLaw (topV onlyState freeReward 0) -
        baseValue (gradientTrajectory (barrierObjective baseValue (barrierWeight 0 2 1))
          (1/1) 0 t)) ≤ 2 := by
  obtain ⟨σ,hσ,_,h⟩ := barrier_rate_full_support onlyState startLaw 0 le_rfl zero_lt_one
    freeReward free_range full_unit
  specialize h startLaw 2 1 (by norm_num) zero_lt_one 80
  rw [unit_mismatch σ] at h
  exact h (flat_smooth _) (by norm_num [barrierWeight]) (by norm_num [barrierBudget])

end Tests.BarrierRateCanary
