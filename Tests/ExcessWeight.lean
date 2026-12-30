import BanditRLProof.RL.ExcessWeight

namespace Tests.ExcessWeightCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem update_zero :
    excessPower 0 0 * (1 + ((0 : ℕ):ℝ)⁻¹) + ((0 : ℕ):ℝ)⁻¹ = excessPower 0 (0+1) :=
  excess_increment 0 0

theorem update_interior :
    excessPower 4 2 * (1 + ((4 : ℕ):ℝ)⁻¹) + ((4 : ℕ):ℝ)⁻¹ = excessPower 4 (2+1) :=
  excess_increment 4 2

theorem series_zero :
    excessPower 0 0 = ((0 : ℕ):ℝ)⁻¹ * ∑ i ∈ range 0, (1 + ((0 : ℕ):ℝ)⁻¹)^i :=
  excess_series 0 0

theorem series_interior :
    excessPower 4 2 = ((4 : ℕ):ℝ)⁻¹ * ∑ i ∈ range 2, (1 + ((4 : ℕ):ℝ)⁻¹)^i :=
  excess_series 4 2

theorem range_initial :
    excessPower 1 0 ∈ Set.Icc 0 (Real.exp 1 - 1) :=
  excess_horizon 1 0 (by decide) (by decide)

theorem range_endpoint :
    excessPower 4 4 ∈ Set.Icc 0 (Real.exp 1 - 1) :=
  excess_horizon 4 4 (by decide) (by decide)

end Tests.ExcessWeightCanary
