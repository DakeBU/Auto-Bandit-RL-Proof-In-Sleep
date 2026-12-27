import BanditRLProof.RL.ChainDerivativeProfile
import Tests.ChainScale
import Tests.ChainForcing
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainDerivativeProfileCanary

open BanditRLProof.PolicyGradient Tests.ChainScaleCanary Tests.ChainForcingCanary

def t (H : ℕ) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) := WithLp.toLp 2 (fun _ => 1/4)

theorem strip (H : ℕ) : t H ∈ chainStrip H :=
  fun _ _ => show (1:ℝ)/4 ∈ Set.Ioo (0:ℝ) 1 by norm_num

theorem order_0 : chainSensitivity 4 (t 4) 0 0 ≤ 25/81 := by
  have he := chain_derivative_start 4 (by decide) _ (strip 4) (fun _ _ => le_rfl) 0
  norm_num at he
  exact he

theorem order_1 : chainSensitivity 4 (t 4) 1 0 ≤ 500/81 := by
  have he := chain_derivative_start 4 (by decide) _ (strip 4) (fun _ _ => le_rfl) 1
  norm_num at he
  exact he

theorem order_2 : chainSensitivity 4 (t 4) 2 0 ≤ 40000/81 := by
  have he := chain_derivative_start 4 (by decide) _ (strip 4) (fun _ _ => le_rfl) 2
  norm_num at he
  exact he

theorem simultaneous :
    chainSensitivity 4 (t 4) 2 3 ≤ chainScale 4 5 2 * chainWeight 4 3 :=
  chain_derivative_profile 4 (by decide) _ (strip 4) (fun _ _ => le_rfl) 5 2 (by decide) 3
    (by decide)

theorem terminal_high :
    chainSensitivity 4 (t 4) 5 5 ≤ chainScale 4 5 5 * chainWeight 4 5 :=
  chain_derivative_profile 4 (by decide) _ (strip 4) (fun _ _ => le_rfl) 5 5 le_rfl 5 le_rfl

end Tests.ChainDerivativeProfileCanary
