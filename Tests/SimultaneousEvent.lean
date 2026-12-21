import BanditRLProof.RL.SimultaneousEvent

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.SimultaneousEventCanary

theorem two_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Bool → Ω → Prop)
    (h : ∀ i, ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (3/4) ≤ μ E ∧ ∀ ω ∈ E, G i ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1/2) ≤ μ E ∧
      ∀ ω ∈ E, ∀ i, G i ω := by
  have he := simultaneous μ (1/2) G (by norm_num) (by norm_num) (by
    intro i q _ _ eq
    subst q
    norm_num
    exact h i)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
  exact he

theorem one_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Unit → Ω → Prop) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (h : ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧ ∀ ω ∈ E, G () ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ ω ∈ E, ∀ i, G i ω := by
  apply simultaneous μ p G hp hp'
  intro i q _ _ eq
  subst q
  simpa using h

end Tests.SimultaneousEventCanary
