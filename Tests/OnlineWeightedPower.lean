import BanditRLProof.OnlineWeightedPower
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineWeightedPowerCanary

theorem zero_direction {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p) (x : I → ℝ) :
    (∑ i, |x i| ^ (p-2) * ((0:I → ℝ) i)^2) ≤
      (powerEnergy p x) ^ (1 - 2/p) * (powerSize p (0:I → ℝ))^2 :=
  weighted_power hp x 0

theorem endpoint_zero {I : Type*} [Fintype I] (h : I → ℝ) :
    (∑ i, (0:ℝ) ^ ((2:ℝ)-2) * (h i)^2) = (powerSize 2 h)^2 := by
  simpa using weighted_endpoint (0:I → ℝ) h

theorem fractional_pair : Real.HolderConjugate ((5/2)/((5/2)-2)) ((5/2)/2) :=
  power_pair (by norm_num)

end Tests.OnlineWeightedPowerCanary
