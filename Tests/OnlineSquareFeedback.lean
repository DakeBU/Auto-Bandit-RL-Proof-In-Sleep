import BanditRLProof.OnlineSquareFeedback
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineSquareFeedbackCanary

open BanditRL.OnlineSubgradientPolicy

def alternating (i : ℕ) : ℝ := if i = 0 then 1 else 0

theorem alternating_ok (i : ℕ) : alternating i ∈ Icc (0:ℝ) 1 := by
  unfold alternating
  split <;> norm_num

theorem left_support :
    (-2:ℝ) ∈ SourceSubdifferential (squareStream alternating 0) 0 := by
  simpa [alternating] using square_support alternating 0 0

theorem right_support :
    (2:ℝ) ∈ SourceSubdifferential (squareStream alternating 1) 1 := by
  simpa [alternating] using square_support alternating 1 1

theorem outside_support :
    (6:ℝ) ∈ SourceSubdifferential (squareStream (fun _ => -1) 0) 2 := by
  convert square_support (fun _ => -1) 0 2 using 1
  norm_num

theorem square_endpoint :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn unitInterval (squareStream alternating 0) :=
  square_available alternating 0

theorem modulus_two :
    curvature (squareStream alternating 1) unitInterval.carrier 2 :=
  square_modulus alternating 1

theorem first_direction (η : ℕ → ℝ) :
    selected unitInterval η (squareStream alternating) 0 observedSlope 0 = -2 := by
  rw [observed_square,output_zero]
  norm_num [alternating]

theorem legal_input (η : ℕ → ℝ) (T : ℕ) :
    LegalFeedback unitInterval η (squareStream alternating) 0 observedSlope T :=
  square_feedback η alternating 0 T

end Tests.OnlineSquareFeedbackCanary
