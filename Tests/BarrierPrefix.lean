import BanditRLProof.RL.BarrierPrefix
import Tests.BarrierReturnCeiling
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierPrefixCanary

open BanditRLProof.PolicyGradient Tests.BarrierReturnCeilingCanary

theorem flat_penalty (κ : ℝ) : barrierObjective baseValue κ = fun _ => 0 := by
  funext z
  rw [uniform_penalty_zero baseValue κ z (only_uniform z), reward_zero]

theorem flat_smooth (κ : ℝ) :
    gradientSmooth (tableObjective (barrierObjective baseValue κ)) 1 := by
  rw [flat_penalty]
  change gradientSmooth (fun _ : EuclideanSpace ℝ (Unit × Unit) => (0:ℝ)) 1
  exact ⟨differentiable_const _, fun _ _ => by simp⟩

theorem threshold_equality :
    ∃ t < 32, tableMagnitude (tableGradient (barrierObjective baseValue (1/2))
      (gradientTrajectory (barrierObjective baseValue (1/2)) (1/1) shiftedStart t)) ≤
        (1/2) / (2*(Fintype.card Unit : ℝ)*(Fintype.card Unit : ℝ)) :=
  barrier_prefix_witness onlyState startLaw 0 le_rfl zero_lt_one freeReward free_range
    shiftedStart (only_uniform _) (1/2) 1 (by norm_num) zero_lt_one 32 (by norm_num)
    (flat_smooth _) (by norm_num)

theorem unit_mismatch (σ : Kernel Unit Unit) [IsMarkovKernel σ] :
    stateMismatch (fun u => startLaw.real {u}) (visits (planMass onlyState 0 startLaw σ)) = 1 := by
  have e := (average_flow onlyState σ (show (0:ℝ) ≤ 0 from le_rfl) zero_lt_one startLaw).2.1
  rw [Fintype.sum_prod_type] at e
  simp at e
  have hu : startLaw.real {()} = 1 := by
    rw [startLaw,measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  simp only [stateMismatch, visits, Fintype.sum_unique]
  simp [hu, e]

theorem all_stationary (κ : ℝ) (z : Unit → Unit → ℝ) :
    tableMagnitude (tableGradient (barrierObjective baseValue κ) z) = 0 := by
  rw [flat_penalty]
  simp [tableMagnitude,tableGradient]

end Tests.BarrierPrefixCanary
