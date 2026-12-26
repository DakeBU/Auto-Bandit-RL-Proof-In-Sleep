import BanditRLProof.OnlineLogisticTraining
import Tests.OnlineLogisticSupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineLogisticTrainingCanary

open BanditRL.OnlineTraining Tests.OnlineLogisticSupportCanary

theorem legal_tape {T : ℕ} (η : ℝ) (ω : Fin T → Fin 2) :
    LegalFeedback fullSpace (fun _ => η)
      (tapeLoss (logisticLoss sample signs) (fun _ => 1) ω) 0 canonicalPolicy T := by
  apply oracle_feedback _ _ _ _ _ (Set.mem_univ _) _ (canonicalPolicy_legal _)
  intro t _
  have hf := (logistic_data sample signs binary 1 (fun _ => by simp [sample])).2.2.2.1
  exact (positive_rescale
    (fun v => logisticLoss sample signs v (if k : t < T then ω ⟨t,k⟩ else 0)) 1
    zero_lt_one (hf _)).1

theorem four_round_training :
    trainingGap (logisticLoss sample signs) (fun _ => 1) (fun _ => 1) (1 / 2) canonicalPolicy 4 0 ≤
      1 / 4 := by
  obtain ⟨_, _, hm, hs, hb⟩ := logistic_data sample signs binary 1 (fun _ => by simp [sample])
  have h := training_rate (show 0 < 4 by decide) _ hm hs 1 zero_lt_one hb canonicalPolicy
    (fun ω => legal_tape _ ω) 0
  norm_num [show Real.sqrt 4 = 2 by norm_num] at h
  exact h

theorem nonvacuous_minimum :
    ∃ v : ℝ, (∀ u : ℝ, empirical (logisticLoss sample signs) v + (1/4) * ‖v‖ ^ 2 ≤
      empirical (logisticLoss sample signs) u + (1/4) * ‖u‖ ^ 2) ∧
      (∫ ω : Fin 4 → Fin 2, empirical (logisticLoss sample signs) ((range 4).centerMass
        (fun _ => (1 : ℝ)) (output fullSpace (fun _ => 1/2)
          (tapeLoss (logisticLoss sample signs) (fun _ => 1) ω) 0 canonicalPolicy))
        ∂Measure.pi (fun _ : Fin 4 => (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
      1/4 + (empirical (logisticLoss sample signs) v + (1/4) * ‖v‖ ^ 2) := by
  have h := example_3_5 (show 0 < 4 by decide) sample signs binary 1 (fun _ => by simp [sample])
    zero_lt_one canonicalPolicy (fun ω => legal_tape _ ω)
  norm_num [show Real.sqrt 4 = 2 by norm_num] at h ⊢
  exact h

end Tests.OnlineLogisticTrainingCanary
