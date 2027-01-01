import BanditRLProof.RL.PolicyMean

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.PolicyMeanCanary

theorem two_rewards {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i))
    (μ : Measure S) [IsProbabilityMeasure μ] :
    (∫ x, returnAt M 2 π hp 0 x ∂μ) =
      (∫ z, M.r 0 z ∂pairLaw M μ π 0) + ∫ z, M.r 1 z ∂pairLaw M μ π 1 := by
  have a := policy_mean M μ 2 π hp 0 (by decide)
  rw [stateLaw,policy_mean M μ 2 π hp 1 (by decide)] at a
  simpa [(dated_return M 2 π hp).2.1] using a

theorem unit_continuation (M : Model Unit Unit) (π : ℕ → Unit → Unit) (h : ℕ) :
    (∫ x, ∫ _y, (1:ℝ) ∂M.P h x ∂pairLaw M (Measure.dirac ()) π h) = 1 := by
  have hp : ∀ i, Measurable (π i) := fun _ => measurable_of_countable _
  haveI := (occupancy_laws M (Measure.dirac ()) π hp (h+1)).1
  rw [← next_mean M (Measure.dirac ()) π hp h (fun _ => (1:ℝ)) (integrable_const _)]
  simp

end Tests.PolicyMeanCanary
