import BanditRLProof.RL.SoftmaxKernel
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.SoftmaxKernelCanary

open BanditRLProof.PolicyGradient

def sameRows (s : Fin 5) (_ : Bool) : ℝ := s.val

theorem equal_action_probs (s : Fin 5) (a : Bool) :
    (softmaxTable sameRows s).real {a} = 1/2 := by
  rw [softmax_table_mass]
  simp [softmaxProbability,softmaxDenominator,sameRows]
  field_simp

theorem countable_rows (θ : ℕ → Bool → ℝ) :
    IsMarkovKernel (softmaxTable θ) := softmax_table_markov θ

theorem coin_pay (s : Fin 5) :
    (∫ a, (if a then (2:ℝ) else 4) ∂(softmaxTable sameRows s)) = 3 := by
  rw [softmax_table_integral,Fintype.sum_bool]
  simp only [← softmax_table_mass,equal_action_probs]
  norm_num

theorem one_action (θ : Unit → Unit → ℝ) :
    (softmaxTable θ ()).real {()} = 1 := by
  rw [softmax_table_mass]
  simpa using softmaxProbability_sum (θ ())

theorem row_total (θ : Fin 5 → Bool → ℝ) (s : Fin 5) :
    (softmaxTable θ s).real {true} + (softmaxTable θ s).real {false} = 1 := by
  rw [softmax_table_mass,softmax_table_mass]
  simpa only [Fintype.sum_bool] using softmaxProbability_sum (θ s)

end Tests.SoftmaxKernelCanary
