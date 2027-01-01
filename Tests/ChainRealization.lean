import BanditRLProof.RL.ChainRealization
import Tests.ChainNeighbors
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainRealizationCanary

open BanditRLProof.PolicyGradient Tests.ChainNeighborsCanary

theorem realized_zero :
    ∃ P : Kernel (Fin 2 × Fin 4) (Fin 2), IsMarkovKernel P ∧
      ∀ x, P x = Measure.dirac (chainMove 0 x) :=
  chain_kernel_realized 0

theorem nonterminal_zero (a : Fin 4) (q : Fin 4 → ℝ) :
    chainPayoff 4 q (chainIndex 4 4,a) = 0 := by
  norm_num [chainPayoff,chainIndex]

theorem terminal_profile (a : Fin 4) (q : Fin 4 → ℝ) :
    chainPayoff 4 q (chainIndex 4 5,a) = q a := by
  norm_num [chainPayoff,chainIndex]

theorem bounded_half (x : Fin 6 × Fin 4) :
    chainPayoff 4 (fun _ => 1/2) x ∈ Set.Icc (0:ℝ) 1 :=
  chain_payoff_range 4 _ (fun _ => by norm_num) x

theorem split_first (u v : ℝ) :
    (∫ a, if a = (0:Fin 4) then u else v ∂Measure.dirac (0:Fin 4)) = u := by
  rw [chain_expected_split]
  simp [Measure.real]

theorem split_other (u v : ℝ) :
    (∫ a, if a = (0:Fin 4) then u else v ∂Measure.dirac (3:Fin 4)) = v := by
  rw [chain_expected_split]
  norm_num [Measure.real,Pi.single_eq_of_ne (show (3:Fin 4) ≠ 0 by decide)]

theorem split_constant (μ : Measure (Fin 4)) [IsProbabilityMeasure μ] (v : ℝ) :
    (∫ a, if a = (0:Fin 4) then v else v ∂μ) = v := by
  rw [chain_expected_split]
  ring

end Tests.ChainRealizationCanary
