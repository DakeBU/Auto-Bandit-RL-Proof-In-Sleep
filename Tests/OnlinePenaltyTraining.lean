import BanditRLProof.OnlinePenaltyTraining
import BanditRLProof.OnlineLogisticSeparation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyTrainingCanary

open BanditRL.OnlineTraining

def zeroCost (_ : ℝ) (_ : Fin 2) : ℝ := 0

theorem zero_measurable : Measurable (fun r : ℝ × Fin 2 => zeroCost r.1 r.2) :=
  measurable_const

theorem square_measurable : Measurable (fun r : ℝ × Fin 2 => penaltySample 2 zeroCost r.1 r.2) :=
  penalty_measurable 2 zeroCost zero_measurable

theorem zero_slope (i : Fin 2) (x : ℝ) :
    (0 : ℝ) ∈ SourceSubdifferential (fun z => (zeroCost z i : EReal)) x := by
  intro z
  simp [zeroCost]

theorem zero_admissible (i : Fin 2) :
    SubdifferentiableOn fullSpace (fun z => (zeroCost z i : EReal)) :=
  ⟨⟨fun _ => EReal.coe_ne_bot _,0,0,rfl⟩,fun x _ => ⟨_,zero_slope i x⟩⟩

theorem zero_support_bound (i : Fin 2) (x b : ℝ)
    (hb : b ∈ SourceSubdifferential (fun v => (zeroCost v i : EReal)) x) : ‖b‖ ≤ 0 :=
  all_supports_bounded (fun z => zeroCost z i) 0
    (fun v => ⟨0,zero_slope i v,by norm_num⟩) x b hb

theorem square_modulus (i : Fin 2) :
    curvature (fun x => (penaltySample 2 zeroCost x i : EReal)) (penaltyBall 2).carrier 2 :=
  (penalty_training 2 (by norm_num) zeroCost zero_admissible 0 zero_support_bound).2.1 i

theorem square_norm (i : Fin 2) (b : ℝ)
    (hb : b ∈ SourceSubdifferential (fun v => (penaltySample 2 zeroCost v i : EReal)) 1) :
    ‖b‖ ≤ 2 := by
  have h := (penalty_training 2 (by norm_num) zeroCost zero_admissible 0 zero_support_bound).2.2
    i 1 (by norm_num [penalty_membership]) b hb
  norm_num at h
  exact h

end Tests.OnlinePenaltyTrainingCanary
