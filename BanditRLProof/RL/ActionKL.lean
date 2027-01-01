import BanditRLProof.RL.CoveredIteration
import BanditRLProof.RL.UniformRowKL
import BanditRLProof.OnlineEntropyKLBoundary

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 126–128.
Specialize the finite KL sum to a comparator and a softmax row. Connect the existing entropy and uniform-row definitions.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def actionKL {A : Type*} [Fintype A] [Nonempty A] (u z : A → ℝ) : ℝ :=
  ∑ a, u a * Real.log (u a / softmaxProbability z a)

theorem actionKL_fin {d : ℕ} [Nonempty (Fin d)] (u z : Fin d → ℝ) :
    actionKL u z = BanditRL.OnlineEntropy.KLBoundary.finiteKL u (softmaxProbability z) := by
  rfl

theorem actionKL_uniform {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) :
    actionKL (fun _ => 1 / (Fintype.card A : ℝ)) z = uniformRowKL z := by
  rfl

theorem actionKL_self {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) :
    actionKL (softmaxProbability z) z = 0 := by
  unfold actionKL
  apply sum_eq_zero
  intro a _
  rw [div_self (softmaxProbability_pos z a).ne', Real.log_one, mul_zero]

end BanditRLProof.PolicyGradient
