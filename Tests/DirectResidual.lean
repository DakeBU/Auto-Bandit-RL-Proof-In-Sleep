import BanditRLProof.RL.DirectResidual
import Tests.DirectRow
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace Tests.DirectResidualCanary

open BanditRLProof.PolicyGradient Tests.DirectRowCanary

theorem residual_example : directRow ![1/8,1/2,1/2] (Fin.last 3) = -1/8 := by
  rw [direct_residual]
  norm_num [Fin.sum_univ_succ]

theorem sum_violation : directRow ![1/8,1/2,1/2] ∉ stdSimplex ℝ (Fin 4) := by
  rw [direct_valid]
  norm_num [Fin.sum_univ_succ]

theorem box_failure :
    ∃ z : Fin 3 → ℝ, z 0 < 1/4 ∧ directRow z ∉ stdSimplex ℝ (Fin 4) := by
  obtain ⟨z,_,h,u⟩ := direct_small_counter
  exact ⟨z,h,u⟩

theorem uniform_row : (fun _ : Fin 4 => (1:ℝ)/4) = directRow (fun _ => 1/4) := by
  apply direct_unique _ _ _ (fun _ => rfl)
  exact ⟨fun _ => by norm_num,by norm_num⟩

theorem initial_zero_unique (p : Fin 4 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 4))
    (h : ∀ i : Fin 3, p i.castSucc = 0) :
    p (Fin.last 3) = 1 := by
  rw [direct_unique (fun _ => 0) p hp h,direct_residual]
  norm_num

theorem recover_uniform :
    directRow (fun _ => 1/4) = (fun _ => 1/4) :=
  direct_recover (fun _ : Fin 4 => (1:ℝ)/4) ⟨fun _ => by norm_num, by norm_num⟩

theorem first_separates :
    directRow ![1,0,0] ≠ directRow ![0,0,0] := by
  intro h
  have he := congrFun (direct_injective h) 0
  norm_num at he

end Tests.DirectResidualCanary
