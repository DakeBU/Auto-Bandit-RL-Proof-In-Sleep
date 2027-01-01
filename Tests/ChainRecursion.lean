import BanditRLProof.RL.ChainRecursion
import Tests.LocalDerivativeNorm
import Tests.ChainSensitivity
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainRecursionCanary

open BanditRLProof.PolicyGradient Tests.LocalDerivativeNormCanary Tests.ChainSensitivityCanary

theorem last_first : chainSensitivity 1 r 1 2 ≤ 2 := by
  have he := chain_sensitivity_terminal 1 le_rfl _ row 0
  norm_num at he
  exact he

theorem last_second : chainSensitivity 1 r 2 2 = 0 :=
  chain_sensitivity_vanish 1 le_rfl _ row 2 le_rfl

theorem last_high : chainSensitivity 1 r 31 2 = 0 :=
  chain_sensitivity_vanish 1 le_rfl _ row 31 (by decide)

theorem first_step : chainSensitivity 1 r 1 1 ≤ 108/169 := by
  have he := chain_sensitivity_middle 1 le_rfl _ row 0 0 (by decide)
  have e : chainRight 1 r (0+1) = 1/4 := rfl
  rw [e,zero_last,zero_start,left_first] at he
  norm_num [chainDiscount] at he
  linarith only [he,last_first]

theorem terminal_four (x : EuclideanSpace ℝ (Fin 6 × Fin 3)) (hx : x ∈ chainStrip 4) :
    chainSensitivity 4 x 1 5 ≤ 5 := by
  have he := chain_sensitivity_terminal 4 (by decide) x hx 0
  norm_num at he
  exact he

theorem boundary_free (x : EuclideanSpace ℝ (Fin 6 × Fin 3)) (hx : x ∈ chainStrip 4) :
    chainSensitivity 4 x 2 5 = 0 :=
  chain_sensitivity_vanish 4 (by decide) x hx 2 le_rfl

end Tests.ChainRecursionCanary
