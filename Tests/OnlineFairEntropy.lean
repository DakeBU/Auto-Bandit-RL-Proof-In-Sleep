import BanditRLProof.OnlineFairEntropy
import Mathlib.Tactic

open BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineFairEntropyCanary

open BanditRL.OnlineBinomial

theorem zero_mass :
    bernoulliKLCore 0 (1/2) = Real.log 2 := by
  rw [fair_entropy_gap, Real.binEntropy_zero, sub_zero]

theorem unit_mass :
    bernoulliKLCore 1 (1/2) = Real.log 2 := by
  rw [fair_entropy_gap, Real.binEntropy_one, sub_zero]

theorem centered_margin :
    quarticMargin (1/2) = 0 ∧ quarticSlope (1/2) = 0 := by
  constructor
  · simp [quarticMargin, one_div]
  · norm_num [quarticSlope]

theorem center_flat : HasDerivAt quarticMargin 0 (1/2) := by
  rw [← centered_margin.2]
  exact quartic_margin_deriv _ (by constructor <;> norm_num)

theorem turn_between :
    7/8 < quarticTurn ∧ quarticTurn < 9/10 := by
  obtain ⟨h, _, e⟩ := quartic_turn_spec
  constructor <;> nlinarith

end Tests.OnlineFairEntropyCanary
