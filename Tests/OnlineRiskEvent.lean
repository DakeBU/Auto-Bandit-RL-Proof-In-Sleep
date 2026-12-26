import BanditRLProof.OnlineRiskEvent
import Tests.OnlineDecisionAverage
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineRiskEventCanary

open BanditRL.OnlineRisk Tests.OnlineConditionalRiskCanary Tests.OnlineDecisionAverageCanary

def mixedLoss (v : segment) (b : Bool) : ℝ :=
  if b then (v : ℝ)^2 else 1 - (v : ℝ)^2

theorem mixed_range (v : segment) (b : Bool) :
    mixedLoss v b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b
  · have h := inside v
    simp only [Set.mem_Icc] at h
    constructor <;> simp only [mixedLoss, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · exact inside v

theorem mixed_measurable : Measurable (Function.uncurry mixedLoss) := by
  have he : MeasurableSet {p : segment × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hs : Measurable (fun p : segment × Bool => (p.1 : ℝ)^2) :=
    measurable_fst.subtype_val.pow_const _
  exact Measurable.ite he hs (measurable_const.sub hs)

theorem mixed_mean (v : segment) : population fair mixedLoss v = 1/2 := by
  rw [population, fair, PMF.integral_eq_sum]
  norm_num [mixedLoss, PMF.uniformOfFintype_apply, Fintype.sum_bool, ENNReal.toReal_inv]
  ring

theorem one_sample_reverses :
    (mixedLoss negPoint false + mixedLoss posPoint false) / 2 < mixedLoss center false := by
  norm_num [mixedLoss, negPoint, posPoint, center]

theorem mixed_integrable (v : segment) : Integrable (mixedLoss v) fair :=
  (measurable_risk_at fair mixedLoss mixed_measurable mixed_range
    (fun _ : Bool => v) measurable_const).2 v

theorem mixed_convex : ConvexOn ℝ segment (fun _ => (1:ℝ)/2) :=
  convexOn_const _ (convex_Icc _ _)

theorem mixed_event (b : ℝ) :
    ∃ A : (ℕ → Bool) → segment, Measurable A ∧
      law.real {ω | (∑ t ∈ range 2, population fair mixedLoss (endpoints t ω)) / 2 ≤ b} ≤
        law.real {ω | population fair mixedLoss (A ω) ≤ b} := by
  obtain ⟨A, ha, _, _, h⟩ := decision_event law fair segment _ mixed_convex mixedLoss
    mixed_measurable mixed_range (fun v => (mixed_mean v).symm) endpoints 2 (by decide)
    (fun _ _ => measurable_const) b
  exact ⟨A, ha, by simpa only [Nat.cast_ofNat] using h⟩

end Tests.OnlineRiskEventCanary
