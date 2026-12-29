import BanditRLProof.OnlineDecisionAverage
import BanditRLProof.OnlineRiskDeviation

/-!
Francesco Orabona, arXiv 1912.13213v10, after Theorem 3.10, printed p. 29, PDF p. 41.
A joint unit loss makes the risk measurable. Compare the two success events at a common threshold by a pathwise Jensen inequality.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

theorem measurable_risk_at {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    (A : Ω → V) (ha : Measurable A) :
    Measurable (fun ω => population ρ f (A ω)) ∧ ∀ v, Integrable (f v) ρ := by
  have sm : StronglyMeasurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right
  refine ⟨sm.measurable.comp ha, fun v => ?_⟩
  have h : Measurable (f v) := hf.comp (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound h.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb v z).1]
    exact (hb v z).2

theorem decision_event {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (V : Set E) (F : E → ℝ) (hc : ConvexOn ℝ V F)
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ v : V, F v = population ρ f v)
    (X : ℕ → Ω → V) (T : ℕ) (hT : 0 < T)
    (hx : ∀ t < T, Measurable (X t)) (b : ℝ) :
    ∃ A : Ω → V, Measurable A ∧ (∀ ω, (A ω : E) = (T : ℝ)⁻¹ • ∑ t ∈ range T, (X t ω : E)) ∧
      MeasurableSet {ω | population ρ f (A ω) ≤ b} ∧
      P.real {ω | (∑ t ∈ range T, population ρ f (X t ω)) / (T : ℝ) ≤ b} ≤
        P.real {ω | population ρ f (A ω) ≤ b} := by
  obtain ⟨A, ha, havg⟩ := decision_average V hc.1 X T hT hx
  have hm := (measurable_risk_at ρ f hf hb A ha).1
  refine ⟨A, ha, havg, measurableSet_le hm measurable_const, measureReal_mono ?_⟩
  intro ω hw
  have he := (decision_jensen V F hc (fun t => (X t ω : E)) T hT
    (fun t _ => (X t ω).property)).2
  rw [← havg ω, hF] at he
  simp only [hF] at he
  exact he.trans hw

end BanditRL.OnlineRisk
