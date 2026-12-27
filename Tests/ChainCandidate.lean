import BanditRLProof.RL.ChainCandidate
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainCandidateCanary

open BanditRLProof.PolicyGradient

theorem length_zero : (1-chainDiscount 0)⁻¹ = 1 := by
  simpa using chain_horizon_cost 0

theorem cost_four : (1-chainDiscount 4)⁻¹ = 5 := by
  have h := chain_horizon_cost 4
  norm_num at h
  exact h

theorem arbitrary_dynamics (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π] (s : Fin 6) :
    stateValue P π (chainPayoff 4 (fun _ => 1)) (chainDiscount 4) s ∈ Set.Icc (0:ℝ) 5 := by
  have h := chain_candidate_cap 4 P (fun _ => 1) (by simp) π s
  norm_num at h ⊢
  exact h

theorem upper_four (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x))
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < 4, (π (chainIndex 4 (j+1))).real {0} ≤ 1/4) :
    stateValue P π (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) ≤ 25/81 := by
  have he := chain_candidate_bound 4 P hP (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)
    (fun a => by by_cases ha : a = 0 <;> simp [ha]) π hp
  norm_num at he ⊢
  exact he

theorem unit_upper (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x))
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < 4, (π (chainIndex 4 (j+1))).real {0} ≤ 1/4) :
    stateValue P π (chainPayoff 4 (fun _ => 1)) (chainDiscount 4) (chainIndex 4 0) ≤ 25/81 := by
  have he := chain_candidate_bound 4 P hP (fun _ => 1) (by simp) π hp
  norm_num at he ⊢
  exact he

theorem empty_upper (P : Kernel (Fin 2 × Fin 4) (Fin 2)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 0 x))
    (π : Kernel (Fin 2) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 0 (fun _ => 1)) (chainDiscount 0) (chainIndex 0 0) ≤ 1 := by
  simpa using chain_candidate_bound 0 P hP (fun _ => 1) (by simp) π
    (fun j hj => by omega)

end Tests.ChainCandidateCanary
