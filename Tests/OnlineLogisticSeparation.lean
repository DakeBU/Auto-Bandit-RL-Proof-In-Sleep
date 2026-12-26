import BanditRLProof.OnlineLogisticSeparation
import Tests.OnlineLogisticSupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineLogisticSeparationCanary

open BanditRL.OnlineTraining Tests.OnlineLogisticSupportCanary

theorem no_separation : ¬ ∃ x : ℝ, ∀ i, 0 < signs i * inner ℝ (sample i) x := by
  rintro ⟨x, hx⟩
  have h := hx 0
  have k := hx 1
  norm_num [signs, sample, RCLike.inner_apply'] at h k
  linarith

theorem other_separator :
    ¬ ∃ x : ℝ, ∀ u : ℝ, empirical (logisticLoss sample (fun _ => 1)) x ≤
      empirical (logisticLoss sample (fun _ => 1)) u :=
  (strict_separation sample (fun _ => 1) 1 (fun _ => by norm_num [sample, RCLike.inner_apply'])).2.2

theorem separated_infimum :
    IsGLB (Set.range (empirical (logisticLoss sample (fun _ => 1)))) 0 :=
  (strict_separation sample (fun _ => 1) 1 (fun _ => by norm_num [sample, RCLike.inner_apply'])).2.1

theorem zero_margin (x : ℝ) :
    empirical (logisticLoss (fun _ : Fin 2 => (0 : ℝ)) signs) x = Real.log 2 :=
  logistic_zero _ _ (fun _ => by simp) x

theorem zero_margin_attained :
    ∃ x : ℝ, ∀ u : ℝ, empirical (logisticLoss (fun _ : Fin 2 => (0 : ℝ)) signs) x ≤
      empirical (logisticLoss (fun _ : Fin 2 => (0 : ℝ)) signs) u :=
  ⟨0, fun u => by rw [zero_margin, zero_margin]⟩

end Tests.OnlineLogisticSeparationCanary
