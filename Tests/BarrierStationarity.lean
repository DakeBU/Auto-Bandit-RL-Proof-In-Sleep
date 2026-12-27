import BanditRLProof.RL.BarrierStationarity
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierStationarityCanary

open BanditRLProof.PolicyGradient

def pairTable (_ : Unit) (b : Bool) : ℝ := if b then 3 else -4

theorem magnitude_five : tableMagnitude pairTable = 5 := by
  norm_num [tableMagnitude,pairTable]

theorem negative_entry : |pairTable () false| ≤ 5 :=
  (table_coordinate_le _ () false).trans_eq magnitude_five

theorem tight_floor :
    (1/2:ℝ)/2 ≤ 1/4 := by
  apply barrier_probability_floor 2 1 (1/4) 0 (1/2) <;> norm_num

theorem floor_needs_penalty :
    (0:ℝ)*((1/10)*0)+0*(1/2-1/10) ≤ 0*(1/2)/2 ∧ ¬ (1/2:ℝ)/2 ≤ 1/10 := by
  norm_num

theorem signed_mass_counterexample :
    (1:ℝ)*(1*3)+1*(-4-1) ≤ 1*(-4)/2 ∧ ¬ (1:ℝ)*3 ≤ 2*1 := by norm_num

theorem zero_penalty_covered :
    (1:ℝ)*0 ≤ 2*0 := by
  apply barrier_scaled_gap 0 1 (1/5) 0 (1/2) 1 <;> norm_num

theorem zero_training :
    (0:ℝ)*7 ≤ 2*0 := by
  apply barrier_scaled_gap 0 0 (1/8) 7 (1/2) 0 <;> norm_num

theorem negative_advantage :
    (1:ℝ)*(-5) ≤ 2*1 := by
  apply barrier_scaled_gap 1 1 (1/2) (-5) (1/2) 1 <;> norm_num

end Tests.BarrierStationarityCanary
