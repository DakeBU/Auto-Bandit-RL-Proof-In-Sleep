import BanditRLProof.OnlineTrainingAverages
import Tests.OnlineHingeTraining
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineTrainingAveragesCanary

open BanditRL.OnlineTraining Tests.OnlineHingeTrainingCanary

theorem tags_binary (i : Fin 3) : tags i = -1 ∨ tags i = 1 := by
  unfold tags
  split <;> simp

theorem norm_feature (i : Fin 3) : ‖feature i‖ ≤ 1 := by simp [feature]

theorem legal_run (α : ℕ → ℝ) (η : ℝ) {T : ℕ} (h : ∀ t < T, 0 < α t)
    (p : SupportPolicy (E := ℝ)) (hp : OracleLaw fullSpace p) (ω : Fin T → Fin 3) :
    LegalFeedback fullSpace (fun _ => η) (tapeLoss (labeledHinge feature tags) α ω) 0 p T := by
  apply oracle_feedback _ _ _ _ _ (Set.mem_univ _) _ hp
  intro t ht
  have hf := (hinge_training_data feature tags tags_binary 1 norm_feature).2.2.1
  exact (positive_rescale
    (fun v => labeledHinge feature tags v (if k : t < T then ω ⟨t,k⟩ else 0))
    (α t) (h t ht) (hf _)).1

theorem signed_normalization (p : SupportPolicy (E := ℝ)) (hp : OracleLaw fullSpace p) :
    trainingGap (labeledHinge feature tags) weights (fun t => -3 * weights t) 1 p 2 1 = 7 / 27 := by
  rw [average_scale _ _ _ _ (by norm_num)]
  exact exact_training_gap p hp

theorem zero_objective (T : ℕ) :
    trainingGap (labeledHinge (fun _ : Fin 3 => (0 : ℝ)) tags) weights weights
      1 canonicalPolicy T 17 = 0 :=
  (zero_features _ _ (fun _ => by simp) _ _ _ _ _ _).2

theorem pathwise_budget :
    trainingGap (labeledHinge feature tags) weights weights 1 canonicalPolicy 2 1 ≤ 1 := by
  have hw (t : ℕ) (_ : t < 2) : 0 < weights t := by unfold weights; positivity
  have h := trajectory_hinge (T := 2) (by decide) feature tags tags_binary 1 norm_feature
    weights hw 1 zero_lt_one canonicalPolicy (legal_run _ _ hw _ (canonicalPolicy_legal _)) 1
  norm_num [weights, Finset.sum_range_succ] at h
  exact h

end Tests.OnlineTrainingAveragesCanary
