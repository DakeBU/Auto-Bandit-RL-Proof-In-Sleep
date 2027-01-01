import BanditRLProof.OnlineScaledMinimum
import Tests.OnlineScaledFee
import Tests.OnlineScaledComparison

namespace Tests.OnlineScaledMinimumCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy
open Tests.OnlineScaledFeeCanary
open Tests.OnlineScaledComparisonCanary

local notation "TwoFees" => (![1,49/24] : Fin 2 → ℝ)
local notation "HalfMass" => (![1/2,1/2] : Fin 2 → ℝ)
local notation "BothCheap" => (![-1,-7/8] : Fin 2 → ℝ)

theorem zero_step_normalizes (g : Fin 2 → ℝ) :
    ∃ y ∈ nonnegativeMassSimplex 2 1, (∀ i, 0 < y i) ∧
      ∃ r : ℝ, ∀ i, TwoFees i * Real.log (y i / HalfMass i) + 0 * scaledFee 0 (TwoFees i) (g i) = r :=
  scale_normalizer _ _ _ _ two_scale_pos center_valid center_pos

theorem no_motion : scaleStep (1/5) TwoFees BothCheap HalfMass HalfMass :=
  (scale_step_exact _ _ _ _ _ two_scale_pos center_valid center_pos).2
    ⟨center_valid,center_pos,-4/25,common_shift⟩

theorem no_other_solution (y : Fin 2 → ℝ) (h : scaleStep (1/5) TwoFees BothCheap HalfMass y) :
    y = HalfMass :=
  (scale_step_unique _ _ _ _ two_scale_pos center_valid center_pos).unique h no_motion

theorem no_edge_solution : ¬ scaleStep (1/5) TwoFees BothCheap HalfMass (![1,0] : Fin 2 → ℝ) := by
  intro h
  have hp := ((scale_step_exact _ _ _ _ _ two_scale_pos center_valid center_pos).1 h).2.1 1
  norm_num at hp

end Tests.OnlineScaledMinimumCanary
