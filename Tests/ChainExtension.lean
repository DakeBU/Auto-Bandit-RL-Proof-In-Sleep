import BanditRLProof.RL.ChainExtension
import Tests.ChainStrip
import Tests.ChainInterpolation
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainExtensionCanary

open BanditRLProof.PolicyGradient Tests.ChainStripCanary Tests.ChainInterpolationCanary

theorem residual_free (H : ℕ) (r : ℝ) (hr : 0 < r ∧ r < 1) (t : ℝ) :
    WithLp.toLp 2 (fun q : Fin (H+2) × Fin 3 => if q.2 = 0 then r else t) ∈ chainStrip H := by
  intro i _
  exact hr

theorem open_all (H : ℕ) : IsOpen (chainStrip H) := chain_strip_open H

theorem local_smooth : ContDiffAt ℝ ∞ (fun x => chainExtension 1 x 0) (table (1/4)) :=
  (chain_extension_smooth 1 le_rfl 0 (by decide)).contDiffAt
    ((chain_strip_open 1).mem_nhds valid_quarter)

theorem unique_zero (V : ℕ → ℝ) (hl : V 0 = chainDiscount 1 * V 1)
    (hi : V 1 = chainDiscount 1 * ((1/4) * V 2 + (1-1/4) * V 0)) (ht : V 2 = 0) :
    V 0 = 0 := by
  have he := chain_scaled_basis 1 le_rfl _ valid_quarter V hl (by
    intro j hj
    have : j = 0 := by omega
    subst j
    exact hi) 2 le_rfl
  rw [last_basis,ht] at he
  linarith

theorem match_quarter (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π]
    (hm : ∀ s, (π s).real {0} = 1/4) :
    stateValue P π (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0))
      (chainDiscount 1) (chainIndex 1 0) = 1/26 := by
  rw [← chain_extension_agrees 1 le_rfl _ valid_quarter P hP π
    (fun i _ => hm (chainIndex 1 i)) 0 (by decide)]
  exact starts_small

end Tests.ChainExtensionCanary
