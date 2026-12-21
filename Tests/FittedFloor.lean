import BanditRLProof.RL.FittedFloor
import BanditRLProof.RL.Countdown
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.DiscountedRL.Countdown BanditRLProof.DiscountedRL.FittedFloor
noncomputable section
namespace Tests.FittedFloorCanary

theorem full_price {C : ℝ} :
    (∀ x : Pair, 1 ≤ C * logging.real {x}) ↔ 2301 ≤ C := by
  constructor
  · intro h
    have hi := h (initial,true)
    rw [(mass.2 _).1 ⟨by decide,by decide⟩] at hi
    linarith
  · intro h x
    by_cases ht : transient x
    · rw [(mass.2 _).1 ht]
      linarith
    rw [(mass.2 _).2 ht]
    linarith

theorem distinct :
    HistoryCoverage.covers step (Measure.dirac initial) (99/100) logging (2301/100) ∧
    ¬ (∀ x : Pair, 1 ≤ (2301/100) * logging.real {x}) := by
  rw [full_price]
  exact ⟨coverage.2,by norm_num⟩

theorem waiting_chain :
    stateValue step (Kernel.deterministic (fun _ => false) (measurable_of_countable _))
      gain (99/100) initial = 0 := by
  rw [← bridge step gain _ (by norm_num) (by norm_num) gain_range]
  exact waiting_value _ rfl

theorem uninformative :
    100 < 2 * Real.sqrt 2301 * Real.sqrt (3/15340000) / (1-(99:ℝ)/100)^2 := by
  rw [mul_assoc,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2301)]
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < (1-99/100)^2)).mpr
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2301*(3/15340000))]
  norm_num

end Tests.FittedFloorCanary
