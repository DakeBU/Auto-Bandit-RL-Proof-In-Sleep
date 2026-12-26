import BanditRLProof.OnlineRiskDeviation
import Tests.OnlineConditionalRisk
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineRiskDeviationCanary

open BanditRL.OnlineRisk Tests.OnlineConditionalRiskCanary

theorem adaptive_martingale (T : ℕ) :
    ∃ F : Filtration (Fin (T+1)) (inferInstance : MeasurableSpace (ℕ → Bool)),
      Martingale (fun i => deviation fair loss toss adaptive i.val) F law := by
  obtain ⟨F, _, _, hm, _⟩ := deviation_law law fair loss Measurable.of_discrete unit_range toss
    (fun i _ => toss_measure i) (iid T) (fun i _ => toss_law i) adaptive
    (fun i _ => prediction_from_past i)
  exact ⟨F, hm⟩

theorem zero_horizon (ω : ℕ → Bool) : deviation fair loss toss adaptive 0 ω = 0 := by
  simp [deviation]

theorem first_positive (ω : ℕ → Bool) (h : ω 0 = false) :
    deviation fair loss toss adaptive 1 ω = 1/2 := by
  norm_num [deviation, adaptive, two_means, toss, loss, h]

theorem first_negative (ω : ℕ → Bool) (h : ω 0 = true) :
    deviation fair loss toss adaptive 1 ω = -(1/2) := by
  norm_num [deviation, adaptive, two_means, toss, loss, h]

theorem adaptive_path (ω : ℕ → Bool) (h : ω 0 = true) :
    deviation fair loss toss adaptive 2 ω = -(1/2) := by
  norm_num [deviation, sum_range_succ, adaptive, two_means, toss, loss, h]

theorem wrong_comparator_sign (ω : ℕ → Bool) (h : ω 0 = true) :
    comparatorRegret (fun t v => loss v (toss t ω)) (fun _ => true) false 1 = 0 ∧
    deviation fair loss toss (fixed true) 1 ω = 0 ∧
    deviation fair loss toss (fixed false) 1 ω ≤ 0 ∧
    population fair loss false < population fair loss true := by
  norm_num [comparatorRegret, deviation, fixed, two_means, toss, loss, h]

theorem comparator_price (ω : ℕ → Bool) (h : ω 0 = true) :
    -deviation fair loss toss (fixed false) 1 ω = 1/2 := by
  norm_num [deviation, fixed, two_means, toss, loss, h]

end Tests.OnlineRiskDeviationCanary
