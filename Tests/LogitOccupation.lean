import BanditRLProof.RL.LogitOccupation
import Tests.VisitLower
import Tests.LogitUnit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LogitOccupationCanary

open BanditRLProof.PolicyGradient Tests.VisitLowerCanary Tests.LogitUnitCanary

theorem centered_pair :
    let f := fun b : Bool => if b then (2:ℝ) else -2
    (∑ b, (1/2) * f b * ((if b = true then 1 else 0) - (1/2))) = (1:ℝ) := by
  intro f
  have h := centered_indicator (fun _ => 1/2) f (by norm_num [Fintype.sum_bool,f]) true
  exact h.trans (by norm_num [f])

theorem noncentered_pair :
    (∑ b : Bool, (1/2:ℝ) * 1 * ((if b = true then 1 else 0) - (1/2))) ≠ (1/2)*1 := by
  norm_num [Fintype.sum_bool]

theorem hidden_advantage : gainAt (1/2) true true ≠ 0 := by
  rw [gain_true _ (by norm_num) (by norm_num)]
  norm_num

theorem normalized_weight (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    occupancy γ false * softmaxProbability (tableZero false) true * gainAt γ false true = 1/4 := by
  rw [all_low hg hl,balanced_coin,gain_true γ hg hl]
  norm_num

end Tests.LogitOccupationCanary
