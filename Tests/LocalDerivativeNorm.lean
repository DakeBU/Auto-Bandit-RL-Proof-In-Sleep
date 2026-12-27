import BanditRLProof.RL.LocalDerivativeNorm
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.LocalDerivativeNormCanary

open BanditRLProof.PolicyGradient

theorem const_scaling_all (g : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => 3*g y) x‖ = 3 * ‖iteratedFDeriv ℝ m g x‖ :=
  local_scale_norm isOpen_univ x (Set.mem_univ _) _ g 3 (by norm_num) (by intros; rfl) m

theorem const_scaling_zero (g : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => 0*g y) x‖ = 0 :=
  (local_scale_norm isOpen_univ x (Set.mem_univ _) _ g 0 le_rfl
    (fun _ _ => rfl) m).trans (zero_mul _)

theorem at_zero_sum (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ‖iteratedFDeriv ℝ 2 (fun y => f y + g y) 0‖ ≤
      ‖iteratedFDeriv ℝ 2 f 0‖ + ‖iteratedFDeriv ℝ 2 g 0‖ :=
  local_add_norm isOpen_univ 0 (Set.mem_univ _) f g hf.contDiffOn hg.contDiffOn 2

end Tests.LocalDerivativeNormCanary
