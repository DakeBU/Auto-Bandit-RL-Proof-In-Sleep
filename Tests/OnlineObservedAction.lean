import BanditRLProof.OnlineObservedAction
import Tests.OnlineSupportCut
import Tests.OnlineRidgeLoss
import Tests.OnlineTwinBowl

namespace Tests.OnlineObservedActionCanary

open Finset BanditRL.OnlineConvex
open Tests.OnlineSupportCutCanary
open Tests.OnlineRidgeLossCanary
open Tests.OnlineTwinBowlCanary

local notation "Prediction" => (!₂[(3:ℝ),-2])

theorem shifted_at_prediction : shiftedBowl Prediction Prediction = 2 := by
  simpa only [shiftedBowl,sub_self,zero_add] using bowl_tie

theorem shifted_better :
    shiftedBowl Prediction (Prediction - !₂[1,0]) = 1 := by
  have e : Prediction - !₂[1,0] - Prediction + !₂[1,0] = 0 := by abel
  simpa only [shiftedBowl,e] using bowl_smaller

theorem shifted_pair :
    ConvexOn ℝ Set.univ (shiftedBowl Prediction) :=
  shifted_convex Prediction

theorem shifted_choice :
    !₂[(2:ℝ),2] ∈ SourceSubdifferential (fun z => (shiftedBowl Prediction z : EReal)) Prediction :=
  shifted_support Prediction

theorem malicious_second :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, f Prediction < f (Prediction - (1:ℝ) • !₂[2,2]) := by
  obtain ⟨f,h⟩ := observed_action_failure (fun t => if t=0 then 0 else Prediction)
  exact ⟨f 1,by simpa using (h 1).2.2.2 1 zero_lt_one⟩

theorem bad_every_round (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ, ∀ t, ∃ z, f t z < f t (x t) := by
  obtain ⟨f,h⟩ := observed_action_failure x
  exact ⟨f,fun t => (h t).2.2.1⟩

end Tests.OnlineObservedActionCanary
