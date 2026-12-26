import BanditRLProof.OnlineWeightedPath
import Tests.OnlineWeightedSupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineWeightedPathCanary

open BanditRL.OnlineTraining Tests.OnlineWeightedSupportCanary

def sampleTape : Fin 2 → Fin 2 := id
def weights (i : ℕ) : ℝ := if i = 0 then 1 else 3

theorem weight_pos (i : ℕ) : 0 < weights i := by
  unfold weights
  split <;> norm_num

theorem charged_sample : tapeLoss cost weights sampleTape 1 1 = ((3:ℝ) : EReal) := by
  norm_num [tapeLoss,cost,weights]

theorem on_tape (η : ℕ → ℝ) :
    ‖selected field01 η (tapeLoss cost weights sampleTape) 1 canonicalPolicy 1‖ ≤ 9 := by
  have h := weighted_support field01 cost square_global 3 cross_interval weights
    (fun i _ => weight_pos i) sampleTape η canonicalPolicy (canonicalPolicy_legal field01)
    1 ⟨by norm_num,le_rfl⟩ 1 (by decide)
  norm_num [weights] at h ⊢
  exact h

theorem path_bound :
    regret field01 (curvedStep (fun i => weights i * 2))
      (tapeLoss cost weights sampleTape) 1 canonicalPolicy 0 2 ≤ 117/16 := by
  have h := weighted_regret field01 cost square_global 2 (by norm_num) square_curved
    3 cross_interval weights (fun i _ => weight_pos i) sampleTape canonicalPolicy
    (canonicalPolicy_legal field01) 1 ⟨by norm_num,le_rfl⟩ 0 ⟨le_rfl,by norm_num⟩
  norm_num [Finset.sum_range_succ,weights] at h ⊢
  exact h

theorem no_losses :
    regret field01 (curvedStep (fun i => weights i * 2))
      (tapeLoss cost weights (Fin.elim0 : Fin 0 → Fin 2)) 1 canonicalPolicy 0 0 ≤ 0 := by
  simpa using weighted_regret field01 cost square_global 2 (by norm_num) square_curved
    3 cross_interval weights (fun i _ => weight_pos i) (Fin.elim0 : Fin 0 → Fin 2) canonicalPolicy
    (canonicalPolicy_legal field01) 1 ⟨by norm_num,le_rfl⟩ 0 ⟨le_rfl,by norm_num⟩

end Tests.OnlineWeightedPathCanary
