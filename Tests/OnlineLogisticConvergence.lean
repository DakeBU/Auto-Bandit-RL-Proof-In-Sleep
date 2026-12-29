import BanditRLProof.OnlineLogisticConvergence
import Tests.OnlineLogisticProtocol
import Tests.OnlineLogisticSpecialCases
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace Tests.OnlineLogisticConvergenceCanary

open BanditRL.OnlineTraining Tests.OnlineLogisticProtocolCanary Tests.OnlineLogisticSpecialCasesCanary

theorem signed_pair_radius (_ : Fin 2) : ‖(1:ℝ)‖ ≤ 1 := by simp

theorem opposing_bound :
    let z := fun _ : Fin 2 => (1:ℝ)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℕ, 0 < T →
      trainedLogisticRisk z twoSigns 1 canonicalPolicy T -
        sInf (Set.range (empirical (logisticLoss z twoSigns))) ≤
      (1 / 2 + a + b * Real.log (T : ℝ)^2) / Real.sqrt (T:ℝ) := by
  intro z
  obtain ⟨a,b,ha,hb,h⟩ := problem_3_1 z twoSigns two_labels 1 signed_pair_radius one_pos
  exact ⟨a,b,ha,hb,fun T ht => (h T ht canonicalPolicy (logistic_feedback _ _ _ _)).2⟩

theorem zero_limit :
    Tendsto (fun T => trainedLogisticRisk unitFeature unitClass 1 canonicalPolicy T)
      atTop (𝓝 0) := by
  have h := logistic_training_limit unitFeature unitClass unit_labels 1 radius_one one_pos
  have g := (strict_separation unitFeature unitClass 1 strictly_better).2.1
  rwa [g.csInf_eq (Set.range_nonempty _)] at h

theorem opposing_limit :
    let z := fun _ : Fin 2 => (1:ℝ)
    Tendsto (fun T => trainedLogisticRisk z twoSigns 1 canonicalPolicy T) atTop
      (𝓝 (sInf (Set.range (empirical (logisticLoss z twoSigns))))) :=
  logistic_training_limit (fun _ => 1) twoSigns two_labels 1 signed_pair_radius one_pos

theorem signed_constants :
    Tendsto (fun T : ℕ => ((-7:ℝ) + 2 * Real.log (T:ℝ)^2) / Real.sqrt (T:ℝ))
      atTop (𝓝 0) :=
  log_squared_over_root (-7) 2

end Tests.OnlineLogisticConvergenceCanary
