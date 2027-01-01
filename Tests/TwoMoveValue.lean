import BanditRLProof.RL.TwoMoveValue
import Tests.SoftmaxKernel
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TwoMoveValueCanary

open BanditRLProof.PolicyGradient Tests.SoftmaxKernelCanary

def forkDynamics := Kernel.deterministic forkStep (measurable_of_countable _)

instance forkMarkov : IsMarkovKernel forkDynamics := by unfold forkDynamics; infer_instance

theorem first_arrows : forkStep (0,false) = 1 ∧ forkStep (0,true) = 2 := by decide

theorem next_arrows : forkStep (1,false) = 4 ∧ forkStep (1,true) = 3 := by decide

theorem final_loops (a : Bool) :
    forkStep (2,a) = 2 ∧ forkStep (3,a) = 3 ∧ forkStep (4,a) = 4 := by
  cases a <;> decide

theorem payment_site (r : ℝ) :
    forkPay r (0,false) = 0 ∧ forkPay r (0,true) = 0 ∧
    forkPay r (1,true) = r ∧ forkPay r (1,false) = 0 := by
  simp [forkPay]

theorem terminal_values (π : Kernel (Fin 5) Bool) [IsMarkovKernel π] :
    stateValue forkDynamics π (forkPay 1) (1/2) 2 = 0 ∧
    stateValue forkDynamics π (forkPay 1) (1/2) 3 = 0 ∧
    stateValue forkDynamics π (forkPay 1) (1/2) 4 = 0 := by
  have h := fork_absorbs π 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem flat_discount (π : Kernel (Fin 5) Bool) [IsMarkovKernel π] :
    stateValue forkDynamics π (forkPay 1) 0 0 = 0 := by
  unfold forkDynamics
  rw [fork_value _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  ring

theorem flat_reward (π : Kernel (Fin 5) Bool) [IsMarkovKernel π] (γ : ℝ) (h : γ ∈ Set.Ico (0:ℝ) 1) :
    stateValue forkDynamics π (forkPay 0) γ 0 = 0 := by
  unfold forkDynamics
  rw [fork_value _ _ _ (by norm_num) h.1 h.2]
  ring

end Tests.TwoMoveValueCanary
