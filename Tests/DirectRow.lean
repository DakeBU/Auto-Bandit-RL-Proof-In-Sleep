import BanditRLProof.RL.DirectRow
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace Tests.DirectRowCanary

open BanditRLProof.PolicyGradient

theorem corner_zero : directRow (fun _ => 0) (Fin.last 3) = 1 := by
  rw [direct_residual]
  norm_num

theorem corner_first : directRow ![1,0,0] 0 = 1 :=
  direct_free _ (0:Fin 3)

theorem boundary_residual : directRow ![1/4,1/4,1/2] (Fin.last 3) = 0 := by
  rw [direct_residual]
  norm_num [Fin.sum_univ_succ]

theorem balanced_row : directRow ![1/4,1/4,1/4] ∈ stdSimplex ℝ (Fin 4) := by
  rw [direct_valid]
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

theorem boundary_valid : directRow ![1/4,1/4,1/2] ∈ stdSimplex ℝ (Fin 4) := by
  rw [direct_valid]
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

theorem signed_sum : ∑ a, directRow ![-1,0,0] a = 1 :=
  direct_sum _

theorem signed_invalid : directRow ![-1,0,0] ∉ stdSimplex ℝ (Fin 4) := by
  intro h
  have t := ((direct_valid _).mp h).1 0
  norm_num at t

end Tests.DirectRowCanary
