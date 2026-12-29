import BanditRLProof.OnlineLogisticSupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineLogisticSupportCanary

open BanditRL.OnlineTraining

def sample : Fin 2 → ℝ := fun _ => 1
def signs : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

theorem binary (i : Fin 2) : signs i = -1 ∨ signs i = 1 := by
  fin_cases i <;> simp [signs]

theorem origin_support (i : Fin 2) :
    -(signs i) / 2 ∈ SourceSubdifferential (fun v => (logisticLoss sample signs v i : EReal)) 0 := by
  have h := (logistic_support sample signs 0 i).1
  simp only [inner_zero_right, mul_zero, neg_zero, Real.exp_zero, sample, smul_eq_mul, mul_one] at h
  convert h using 1
  ring

theorem arbitrary_label :
    ∃ b ∈ SourceSubdifferential (fun v =>
      (logisticLoss sample (fun _ => 4) v 0 : EReal)) 0, 1 < ‖b‖ := by
  refine ⟨_, (logistic_support sample (fun _ => 4) 0 0).1, ?_⟩
  norm_num [sample, smul_eq_mul, Real.norm_eq_abs]

end Tests.OnlineLogisticSupportCanary
