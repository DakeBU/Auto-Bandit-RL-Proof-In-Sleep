import BanditRLProof.OnlineLogisticSpecialCases
import Tests.OnlineLogisticProtocol
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace Tests.OnlineLogisticSpecialCasesCanary

open BanditRL.OnlineTraining Tests.OnlineLogisticProtocolCanary

theorem signed_unit (i) : 1 ≤ unitClass i * inner ℝ (unitFeature i) 1 := by
  change (1:ℝ) ≤ 1 * (1 * 1)
  norm_num

theorem strictly_better (i) : 0 < unitClass i * inner ℝ (unitFeature i) 1 :=
  zero_lt_one.trans_le (signed_unit i)

theorem no_minimum : ¬ ∃ x, ∀ u,
    empirical (logisticLoss unitFeature unitClass) x ≤
      empirical (logisticLoss unitFeature unitClass) u :=
  (strict_separation unitFeature unitClass 1 strictly_better).2.2

theorem comparison_zero (T : ℕ) (ht : 0 < T) :
    trainedLogisticRisk unitFeature unitClass 1 canonicalPolicy T ≤
      Real.log 2 + 1 / (2 * Real.sqrt (T:ℝ)) := by
  have h := logistic_competitor unitFeature unitClass unit_labels 1 radius_one one_pos
    T ht canonicalPolicy (logistic_feedback _ _ _ _) 0
  norm_num [empirical, logisticLoss] at h ⊢
  exact h

theorem attained_blank (T : ℕ) (ht : 0 < T) :
    trainedLogisticRisk blankPair twoSigns 1 canonicalPolicy T -
      sInf (Set.range (empirical (logisticLoss blankPair twoSigns))) ≤
        1 / (2 * Real.sqrt (T:ℝ)) := by
  have hz := logistic_zero blankPair twoSigns (fun i => by simp [blankPair])
  simpa using attained_logistic_rate blankPair twoSigns two_labels 1
    (fun i => by simp [blankPair]) one_pos T ht canonicalPolicy
    (logistic_feedback _ _ _ _) 0 (fun x => by rw [hz, hz])

theorem along_separator :
    empirical (logisticLoss unitFeature unitClass) (Real.log 2) ≤ 1 / 2 := by
  have h := unit_margin_loss unitFeature unitClass 1 signed_unit (Real.log 2)
    (Real.log_nonneg (by norm_num))
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),smul_eq_mul,mul_one] at h
  simpa [one_div] using h

theorem explicit_margin (T : ℕ) (ht : 0 < T) :
    trainedLogisticRisk unitFeature unitClass 1 canonicalPolicy T ≤
      (1 + 1/2 + 1/8 * Real.log (T:ℝ)^2) / Real.sqrt (T:ℝ) := by
  simpa using separated_logistic_rate unitFeature unitClass unit_labels 1 radius_one
    one_pos T ht canonicalPolicy (logistic_feedback _ _ _ _) 1 signed_unit

end Tests.OnlineLogisticSpecialCasesCanary
