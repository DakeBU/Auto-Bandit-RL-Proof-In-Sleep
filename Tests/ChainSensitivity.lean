import BanditRLProof.RL.ChainSensitivity
import Tests.LocalDerivativeNorm
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainSensitivityCanary

open BanditRLProof.PolicyGradient Tests.LocalDerivativeNormCanary

def r : EuclideanSpace ℝ (Fin (1+2) × Fin 3) := WithLp.toLp 2 (fun _ => 1/4)

theorem row : r ∈ chainStrip 1 := by
  intro i _
  change (1:ℝ)/4 ∈ Set.Ioo (0:ℝ) 1
  norm_num

theorem zero_start : chainSensitivity 1 r 0 0 = 1/26 := by
  rw [chain_sensitivity_zero 1 le_rfl _ row _ (by decide)]
  norm_num [chainExtension,chainBasis,chainDiscount,chainRight,r]

theorem zero_last : chainSensitivity 1 r 0 2 = 1/2 := by
  rw [chain_sensitivity_zero 1 le_rfl _ row _ (by decide)]
  have he := chain_extension_terminal 1 le_rfl _ row
  norm_num [chainRight,r] at he
  exact he

theorem profile_quarter : chainSensitivity 1 r 0 0 ≤ 2/3 := by
  have he := chain_sensitivity_base 1 le_rfl _ row
    (by intro j _; exact le_rfl) 0 (by decide)
  norm_num [chainWeight] at he
  exact he

theorem left_first : chainSensitivity 1 r 1 0 = 1/2 * chainSensitivity 1 r 1 1 := by
  have he := chain_sensitivity_left 1 le_rfl _ row 1
  norm_num [chainDiscount] at he ⊢
  exact he

end Tests.ChainSensitivityCanary
