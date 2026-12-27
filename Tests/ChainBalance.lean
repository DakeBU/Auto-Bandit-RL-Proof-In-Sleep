import BanditRLProof.RL.ChainBalance
import Tests.ChainNeighbors
import Tests.ChainRealization
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainBalanceCanary

open BanditRLProof.PolicyGradient Tests.ChainNeighborsCanary Tests.ChainRealizationCanary

theorem instant_start (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1)) 0 (chainIndex 1 0) = 0 := by
  simpa using chain_initial_step 1 P hP (fun _ => 1) (by simp) 0 le_rfl zero_lt_one π

theorem first_half (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 0) =
      (1/2) * stateValue P π (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 1) :=
  chain_initial_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) π

theorem middle_zero (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1)) 0 (chainIndex 1 1) = 0 := by
  simpa using chain_interior_step 1 P hP (fun _ => 1) (by simp) 0 le_rfl zero_lt_one π 0 (by decide)

theorem middle_right (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    let V := stateValue P (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun _ => 1)) (1/2)
    V (chainIndex 1 1) = (1/2) * V (chainIndex 1 2) := by
  simpa [Kernel.deterministic_apply,Measure.real] using
    chain_interior_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num)
      (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _)) 0 (by decide)

theorem middle_left (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    let V := stateValue P (Kernel.deterministic (fun _ : Fin 3 => (2:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun _ => 1)) (1/2)
    V (chainIndex 1 1) = (1/2) * V (chainIndex 1 0) := by
  have he := chain_interior_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num)
    (Kernel.deterministic (fun _ : Fin 3 => (2:Fin 4)) (measurable_of_countable _)) 0 (by decide)
  norm_num [Kernel.deterministic_apply,Measure.real,
    Pi.single_eq_of_ne (show (2:Fin 4) ≠ 0 by decide)] at he ⊢
  exact he

theorem middle_law (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    let V := stateValue P π (chainPayoff 1 (fun _ => 1)) (1/2)
    let t := (π (chainIndex 1 1)).real {0}
    V (chainIndex 1 1) = (1/2) * (t * V (chainIndex 1 2) + (1-t) * V (chainIndex 1 0)) :=
  chain_interior_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) π 0 (by decide)

end Tests.ChainBalanceCanary
