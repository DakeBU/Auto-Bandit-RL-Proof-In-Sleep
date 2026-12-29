import BanditRLProof.RL.ActionKL
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.ActionKLCanary

open BanditRLProof.PolicyGradient

theorem signed_bridge (z : Fin 2 → ℝ) :
    actionKL ![-1,2] z =
      BanditRL.OnlineEntropy.KLBoundary.finiteKL ![-1,2] (softmaxProbability z) :=
  actionKL_fin _ _

theorem single_bridge (u : Fin 1 → ℝ) :
    actionKL u 0 = BanditRL.OnlineEntropy.KLBoundary.finiteKL u (softmaxProbability 0) :=
  actionKL_fin _ _

theorem constant_to_logits (z : Bool → ℝ) :
    actionKL (fun _ => 1/2) z = uniformRowKL z := by
  simpa using actionKL_uniform z

theorem constant_to_zero :
    actionKL (fun _ : Fin 3 => 1/3) 0 = 0 := by
  simpa [uniform_row_zero] using actionKL_uniform (0 : Fin 3 → ℝ)

theorem one_self (z : Unit → ℝ) : actionKL (softmaxProbability z) z = 0 :=
  actionKL_self z

theorem distinct_logits :
    actionKL (softmaxProbability ![3,-7]) ![3,-7] = 0 := actionKL_self _

end Tests.ActionKLCanary
