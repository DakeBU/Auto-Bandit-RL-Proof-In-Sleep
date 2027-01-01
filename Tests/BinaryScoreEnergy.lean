import BanditRLProof.RL.BinaryScoreEnergy
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.BinaryScoreEnergyCanary

open BanditRLProof.RL.AngularLower

theorem fair_gain (s v : ℝ) : binaryEnergy 0 s v = s^2+v^2 := by
  rw [binary_energy_eq _ _ _ (by norm_num)]
  norm_num

theorem positive_extreme : binaryEnergy (1/2) 3 (1/2) = 28/3 := by
  norm_num [binaryEnergy]

theorem negative_extreme : binaryEnergy (-1/2) (-3) (1/2) = 28/3 := by
  norm_num [binaryEnergy]

theorem still_score (u s : ℝ) (h : |u| ≤ 1/2) : binaryEnergy u s 0 = s^2 := by
  rw [binary_energy_eq _ _ _ h]
  simp

theorem orthogonal_gain (m : ℝ) (hm : 0 < m) :
    3*m^2*(binaryEnergy 0 0 (1/(2*m)) - 0^2) ≤ 2 := by
  simpa using binary_energy_cost m 0 0 0 1 hm (by norm_num) (by norm_num)

theorem beyond_window : 3*(binaryEnergy (9/10) 0 (1/2)-0^2) > 2 := by
  norm_num [binaryEnergy]

end Tests.BinaryScoreEnergyCanary
