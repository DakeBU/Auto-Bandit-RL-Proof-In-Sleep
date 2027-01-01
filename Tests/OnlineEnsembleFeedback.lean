import BanditRLProof.OnlineEnsembleFeedback
import Tests.OnlineEnsembleSupport

namespace Tests.OnlineEnsembleFeedbackCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineEnsemble
open scoped NNReal
open Tests.OnlineEnsembleSupportCanary

local notation "EqualWeight" => (fun _ : Fin 2 => (1/2:ℝ))
local notation "TwoPoints" => (![-2,2] : Fin 2 → ℝ)

theorem two_points_mid : ensembleMix EqualWeight TwoPoints = 0 := by
  norm_num [ensembleMix, Fin.sum_univ_two]

theorem two_points_fee : ensembleCharge (-1) TwoPoints 1 = -2 := by
  norm_num [ensembleCharge, show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]

theorem two_points_bill : (∑ i, ensembleCharge (-1) TwoPoints i * EqualWeight i) = 0 := by
  rw [← ensemble_pair, two_points_mid, inner_zero_right]

theorem signed_weights_bill :
    inner ℝ (-1:ℝ) (ensembleMix ![-1,2] TwoPoints - TwoPoints 0) =
      (∑ i, ensembleCharge (-1) TwoPoints i * (![-1,2] : Fin 2 → ℝ) i) -
        ensembleCharge (-1) TwoPoints 0 :=
  ensemble_delta ![-1,2] TwoPoints (-1) 0

theorem two_points_controller (T : ℕ) :
    (∑ _t ∈ range T, inner ℝ (-1:ℝ) (ensembleMix EqualWeight TwoPoints - TwoPoints 1)) =
      ∑ _t ∈ range T, ((∑ i, ensembleCharge (-1) TwoPoints i * EqualWeight i) -
        ensembleCharge (-1) TwoPoints 1) :=
  ensemble_controller (fun _ => EqualWeight) (fun _ => TwoPoints) (fun _ => -1) 1

theorem no_coordinates : ensembleMix (fun _ : Fin 0 => (7:ℝ)) (fun _ => (5:ℝ)) = 0 := by
  simp [ensembleMix]

end Tests.OnlineEnsembleFeedbackCanary
