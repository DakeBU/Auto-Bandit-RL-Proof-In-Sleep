import BanditRLProof.OnlineLogisticRay
import Tests.OnlineMarginSplit
import Tests.OnlineMarginSublevel
import Mathlib.Tactic

open Finset
open scoped Classical

noncomputable section
namespace Tests.OnlineLogisticRayCanary

open BanditRL.OnlineTraining Tests.OnlineMarginSplitCanary Tests.OnlineMarginSublevelCanary

def pointFeature (_ : Fin 1) : ℝ := 1

def signPair : Fin 2 → ℝ := ![1,-1]

theorem unit_score (x : ℝ) : inner ℝ (1:ℝ) x = x := by
  change x * 1 = x
  exact mul_one x

theorem point_loss (x : ℝ) :
    empirical (logisticLoss pointFeature (fun _ => 1)) x =
      Real.log (1 + Real.exp (-x)) := by
  simp [empirical, logisticLoss, pointFeature, unit_score]

theorem total_escape (t : ℝ) :
    marginLoss (fun _ : Fin 2 => t) ≤ 2 * Real.exp (-t) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-t) by positivity)
  simp only [marginLoss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

theorem opposite_scores (x : ℝ) :
    signedMargins (fun _ : Fin 2 => (1:ℝ)) signPair x = ![x,-x] := by
  funext i
  fin_cases i <;> simp [signedMargins, signPair, unit_score]

theorem arbitrary_labels (b : ℝ) :
    ∃ u v C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      empirical (logisticLoss pointFeature (fun _ => b)) (u + t • v) ≤
        sInf (Set.range (empirical (logisticLoss pointFeature (fun _ => b)))) +
          C * Real.exp (-t) :=
  logistic_ray pointFeature (fun _ => b)

end Tests.OnlineLogisticRayCanary
