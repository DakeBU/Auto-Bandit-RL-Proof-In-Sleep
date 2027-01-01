import BanditRLProof.RL.ChainObstruction
import Tests.ChainTable
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainObstructionCanary

open BanditRLProof.PolicyGradient Tests.ChainTableCanary

theorem smooth_boundary : ContDiffAt ℝ ∞ (chainObjective 4) (table 4) :=
  chain_objective_local 4 (by decide) _ (feasible 4)

theorem quarter_excluded : ¬ ∀ s : Fin 6, (fun _ : Fin 6 => (1/4:ℝ)) s < 1/4 :=
  fun h => (lt_irrefl _) (h 0)

theorem positive_gap (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove 4 t)) :
    205/648 ≤ topV P
      (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4)
      (chainIndex 4 0) - chainObjective 4 (table 4) := by
  have he := chain_objective_shortfall 4 (by decide) P hP _ (feasible 4) (strict 4)
  norm_num at he ⊢
  exact he

end Tests.ChainObstructionCanary
