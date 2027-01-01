import BanditRLProof.OnlineLogisticProtocol
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace Tests.OnlineLogisticProtocolCanary

open BanditRL.OnlineTraining

def unitFeature (_ : Fin 1) : ℝ := 1

def unitClass (_ : Fin 1) : ℝ := 1

def blankPair (_ : Fin 2) : ℝ := 0

def twoSigns : Fin 2 → ℝ := ![1,-1]

theorem unit_labels (i) : unitClass i = -1 ∨ unitClass i = 1 := Or.inr rfl

theorem two_labels (i) : twoSigns i = -1 ∨ twoSigns i = 1 := by
  fin_cases i <;> simp [twoSigns]

theorem radius_one (i) : ‖unitFeature i‖ ≤ 1 := by simp [unitFeature]

theorem arbitrary_steps (T : ℕ) (η : ℕ → ℝ) (ω : Fin T → Fin 1) :
    LegalFeedback fullSpace η
      (tapeLoss (logisticLoss unitFeature (fun _ => 3)) (fun _ => 1) ω) 0 canonicalPolicy T :=
  logistic_feedback unitFeature (fun _ => 3) η T ω

theorem singleton_average (R : ℝ) (p : SupportPolicy (E := ℝ)) (ω : Fin 1 → Fin 1) :
    (range 1).centerMass (fun _ => (1:ℝ))
      (output fullSpace (fun _ => 1 / (R * Real.sqrt (1:ℝ)))
        (tapeLoss (logisticLoss unitFeature unitClass) (fun _ => 1) ω) 0 p) = 0 := by
  simp [range_one, Finset.centerMass, output_zero]

theorem first_risk (p : SupportPolicy (E := ℝ)) :
    trainedLogisticRisk unitFeature unitClass 1 p 1 = Real.log 2 := by
  unfold trainedLogisticRisk
  simp only [Nat.cast_one, singleton_average]
  norm_num [empirical, logisticLoss]

theorem blank_risk (T : ℕ) (p : SupportPolicy (E := ℝ)) :
    trainedLogisticRisk blankPair twoSigns 1 p T = Real.log 2 := by
  have h := logistic_zero blankPair twoSigns (fun i => by simp [blankPair])
  simp [trainedLogisticRisk, h]

end Tests.OnlineLogisticProtocolCanary
