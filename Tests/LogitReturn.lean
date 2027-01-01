import BanditRLProof.RL.LogitReturn
import Tests.VisitLower
import Tests.LogitUnit
import Tests.LogitOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LogitReturnCanary

open BanditRLProof.PolicyGradient Tests.VisitLowerCanary Tests.LogitUnitCanary Tests.LogitOccupationCanary

def curve (γ : ℝ) (s a : Bool) (t : ℝ) :=
  logitReturn stayLow (Measure.dirac false) γ onePay (tableZero + t • logitUnit s a)

theorem exact_slope (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    HasDerivAt (curve γ false true) ((1-γ)⁻¹ * (1/4)) 0 := by
  rw [← normalized_weight γ hg hl]
  exact lemma_10_2 stayLow (Measure.dirac false) γ hg hl onePay pay_range tableZero false true

theorem no_discount : deriv (curve 0 false true) 0 = 1/4 := by
  rw [(exact_slope 0 le_rfl zero_lt_one).deriv]
  norm_num

theorem half_discount : deriv (curve (1/2) false true) 0 = 1/2 := by
  rw [(exact_slope (1/2) (by norm_num) (by norm_num)).deriv]
  norm_num

theorem covered_nonzero : deriv (curve (1/2) false true) 0 ≠ 0 := by
  have h := covered_logit_zero stayLow (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    onePay pay_range tableZero false true (by simp [measureReal_def])
  intro he
  have ha : gainAt (1/2) false true = 0 := h.mp he
  rw [gain_true _ (by norm_num) (by norm_num)] at ha
  norm_num at ha

theorem coverage_matters :
    deriv (curve (1/2) true true) 0 = 0 ∧ gainAt (1/2) true true ≠ 0 := by
  refine ⟨?_,hidden_advantage⟩
  have h := (lemma_10_2 stayLow (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    onePay pay_range tableZero true true).deriv
  apply h.trans
  change (1-1/2:ℝ)⁻¹ * (occupancy (1/2) true * _ * _) = 0
  rw [unseen_high (by norm_num) (by norm_num)]
  ring

end Tests.LogitReturnCanary
