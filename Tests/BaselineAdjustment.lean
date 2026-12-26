import BanditRLProof.RL.BaselineAdjustment
import Tests.OnlineSignedStakes
import Tests.BaselineExchange
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Tests.BaselineAdjustmentCanary

open BanditRLProof.PolicyGradient Tests.BaselineExchangeCanary Tests.OnlineFairSignCanary Tests.OnlineSignedStakesCanary BanditRL.OnlineBetting

def valueAt (t : ℕ) (ω : Tape) : ℝ := if t = 0 then bitScore t ω else 0
def adjust (t : ℕ) (ω : Tape) : ℝ :=
  ((1:ℝ)/2)^t • ((valueAt t ω - offset t ω) • bitScore t ω)

theorem raw_exact (ω : Tape) :
    HasSum (fun t => ((1:ℝ)/2)^t • (valueAt t ω • bitScore t ω)) 1 := by
  have h := hasSum_ite_eq (0:ℕ) (1:ℝ)
  convert h using 1
  funext t
  by_cases ht : t = 0
  · subst t
    simp [valueAt, bitScore, clairvoyant_gain]
  · simp [valueAt, ht]

theorem centered_sign_term (t : ℕ) (ω : Tape) :
    adjust t ω = if t = 0 then 1 - 2 * bitScore 0 ω else 0 := by
  by_cases ht : t = 0
  · subst t
    simp [adjust, valueAt, offset, sub_mul, bitScore, clairvoyant_gain]
  · simp [adjust, valueAt, offset, ht]

theorem adjust_value (ω : Tape) :
    (∑' t, adjust t ω) = 1 - 2 * bitScore 0 ω := by
  simp_rw [centered_sign_term]
  simp

theorem adjust_up (ω : Tape) (h : ω 0 = true) :
    (∑' t, adjust t ω) = -1 := by
  rw [adjust_value]
  norm_num [bitScore, toss, signedOutcome, h]

theorem adjust_down (ω : Tape) (h : ω 0 = false) :
    (∑' t, adjust t ω) = 3 := by
  rw [adjust_value]
  norm_num [bitScore, toss, signedOutcome, h]

theorem squared_change (ω : Tape) : ((∑' t, adjust t ω) - 1)^2 = 4 := by
  cases h : ω 0
  · rw [adjust_down ω h]
    norm_num
  · rw [adjust_up ω h]
    norm_num

end Tests.BaselineAdjustmentCanary
