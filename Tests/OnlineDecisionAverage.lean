import BanditRLProof.OnlineDecisionAverage
import Tests.OnlineRiskConversion
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineDecisionAverageCanary

open BanditRL.OnlineRisk Tests.OnlineConditionalRiskCanary

abbrev segment := Set.Icc (-1 : ℝ) 1
def negPoint : segment := ⟨-1, by norm_num [segment]⟩
def posPoint : segment := ⟨1, by norm_num [segment]⟩
def center : segment := ⟨0, by norm_num [segment]⟩
def endpoints (t : ℕ) (_ : ℕ → Bool) : segment := if t = 0 then negPoint else posPoint

theorem inside (v : segment) : (v : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h : -1 ≤ (v : ℝ) := v.property.1
  have k : (v : ℝ) ≤ 1 := v.property.2
  exact ⟨sq_nonneg _, by nlinarith⟩

theorem endpoint_mean (ω : ℕ → Bool) :
    (2 : ℝ)⁻¹ • ∑ t ∈ range 2, (endpoints t ω : ℝ) = 0 := by
  norm_num [sum_range_succ, endpoints, negPoint, posPoint]

theorem endpoint_risk_gap (ω : ℕ → Bool) :
    ((2 : ℝ)⁻¹ • ∑ t ∈ range 2, (endpoints t ω : ℝ)) ^ 2 <
      (∑ t ∈ range 2, (endpoints t ω : ℝ) ^ 2) / 2 := by
  rw [endpoint_mean]
  norm_num [sum_range_succ, endpoints, negPoint, posPoint]

theorem measurable_center :
    ∃ A : (ℕ → Bool) → segment, Measurable A ∧ ∀ ω, A ω = center := by
  obtain ⟨A, ha, havg⟩ := decision_average segment (convex_Icc _ _) endpoints 2
    (by decide) (fun i _ => measurable_const)
  refine ⟨A, ha, fun ω => Subtype.ext ?_⟩
  rw [havg]
  simpa only [Nat.cast_ofNat] using endpoint_mean ω

theorem open_domain (xs : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (hx : ∀ i < T, xs i ∈ Set.Ioo (0 : ℝ) 1) :
    (T : ℝ)⁻¹ • ∑ t ∈ range T, xs t ∈ Set.Ioo (0 : ℝ) 1 :=
  (decision_jensen _ (fun _ => 0) (convexOn_const _ (convex_Ioo _ _)) xs T hT hx).1

end Tests.OnlineDecisionAverageCanary
