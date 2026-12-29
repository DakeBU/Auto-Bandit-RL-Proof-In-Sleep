import BanditRLProof.RL.UniformBarrierGap
import Tests.MismatchProbability
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.UniformBarrierGapCanary

open BanditRLProof.PolicyGradient Tests.MismatchProbabilityCanary

open Tests.StateMismatchCanary Tests.BarrierCoverageCanary Tests.BarrierOptimalityCanary

def shifted (_ : Unit) (_ : Bool) : ℝ := 3

theorem nonzero_logits : shifted ≠ 0 := by
  intro e
  have h := congrFun (congrFun e ()) true
  norm_num [shifted] at h

theorem still_uniform (s : Unit) (b : Bool) :
    softmaxProbability (shifted s) b = 1 / (Fintype.card Bool : ℝ) := by
  simp [softmaxProbability, softmaxDenominator, shifted]
  field_simp

theorem no_penalty (J : (Unit → Bool → ℝ) → ℝ) :
    barrierObjective J (-4) shifted = J shifted :=
  uniform_penalty_zero J _ _ still_uniform

theorem one_reward :
    logitReturn loopZero law 0 (fun _ => 1) shifted ∈ Set.Icc 0 1 := by
  simpa using logit_return_bounds loopZero law 0 le_rfl zero_lt_one (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) shifted

theorem initial_gap (z : Unit → Bool → ℝ) :
    barrierObjective zeroValue 1 z - barrierObjective zeroValue 1 shifted ≤ 2 := by
  have h := uniform_barrier_gap loopZero law (1/2) (by norm_num) (by norm_num)
    noPay zero_reward_bounds 1 zero_le_one shifted still_uniform z
  norm_num at h
  exact sub_le_iff_le_add.mpr h

end Tests.UniformBarrierGapCanary
