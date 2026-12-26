import BanditRLProof.OnlineLogisticComparator
import Tests.OnlineMarginSplit
import Tests.OnlineMarginSublevel
import Tests.OnlineLogisticRay
import Mathlib.Tactic

open Finset
open scoped Classical

noncomputable section
namespace Tests.OnlineLogisticComparatorCanary

open BanditRL.OnlineTraining Tests.OnlineMarginSplitCanary Tests.OnlineMarginSublevelCanary Tests.OnlineLogisticRayCanary

theorem first_horizon (u v : ℝ) :
    ‖u + Real.log (Real.sqrt (1:ℝ)) • v‖^2 ≤ 2 * ‖u‖^2 := by
  simpa using log_ray_budget u v 1 (by decide)

theorem four_observations (u v : ℝ) :
    ‖u + Real.log 2 • v‖^2 ≤ 2 * ‖u‖^2 + (Real.log 4)^2 / 2 * ‖v‖^2 := by
  have h := log_ray_budget u v 4 (by decide)
  norm_num [show Real.sqrt 4 = 2 by norm_num] at h ⊢
  exact h

theorem zero_penalty :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℕ, 0 < T → ∃ x : ℝ,
      empirical (logisticLoss pointFeature (fun _ => 1)) x ≤
        sInf (Set.range (empirical (logisticLoss pointFeature (fun _ => 1)))) +
        (a + b * Real.log (T:ℝ)^2) / Real.sqrt (T:ℝ) := by
  simpa using logistic_comparator pointFeature (fun _ => 1) 0 le_rfl

theorem opposed_data :
    let F := empirical (logisticLoss (fun _ : Fin 2 => (1:ℝ)) signPair)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℕ, 0 < T → ∃ x : ℝ,
      F x + 1 / (2 * Real.sqrt (T:ℝ)) * ‖x‖^2 ≤
        sInf (Set.range F) + (a + b * Real.log (T:ℝ)^2) / Real.sqrt (T:ℝ) :=
  logistic_comparator (fun _ => 1) signPair 1 zero_le_one

end Tests.OnlineLogisticComparatorCanary
