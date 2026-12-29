import BanditRLProof.RL.BarrierGradient
import Tests.UniformRowKL
import Tests.BarrierObjective
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierGradientCanary

open BanditRLProof.PolicyGradient Tests.UniformRowKLCanary Tests.BarrierObjectiveCanary

theorem linear_smooth (x : Bool → Bool → ℝ) : DifferentiableAt ℝ linearPay x := by
  unfold linearPay
  fun_prop

theorem log_deriv_true :
    deriv (fun t : ℝ => ∑ u, ∑ b,
      Real.log (softmaxProbability ((rows + t • logitUnit true true) u) b)) 0 = -1/2 := by
  rw [(row_log_sum rows true true).deriv,show rows true = tilt by ext; simp [rows],tilt_high]
  norm_num

theorem paired :
    ∃ L : (Bool → Bool → ℝ) →L[ℝ] ℝ, HasFDerivAt (barrierObjective linearPay 3) L rows ∧
      ∀ v, L v = ∑ s, ∑ a, tableGradient (barrierObjective linearPay 3) rows s a * v s a :=
  barrier_pairing _ _ _ (linear_smooth _)

theorem high_decreases :
    tableGradient (barrierObjective linearPay 4) rows true true =
      tableGradient linearPay rows true true - 1/2 := by
  rw [barrier_gradient _ _ _ (linear_smooth _),show rows true = tilt by ext; simp [rows],tilt_high]
  norm_num
  ring

theorem low_increases :
    tableGradient (barrierObjective linearPay 4) rows true false =
      tableGradient linearPay rows true false + 1/2 := by
  rw [barrier_gradient _ _ _ (linear_smooth _),show rows true = tilt by ext; simp [rows],tilt_low]
  norm_num

theorem tied_unchanged :
    tableGradient (barrierObjective linearPay 4) rows false true =
      tableGradient linearPay rows false true := by
  rw [barrier_gradient _ _ _ (linear_smooth _),show rows false = 0 by ext; simp [rows]]
  norm_num [softmaxProbability,softmaxDenominator]

end Tests.BarrierGradientCanary
