import BanditRLProof.RL.ChainEndpoint
import Tests.ChainNeighbors
import Tests.ChainRealization
import Tests.ChainBalance
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainEndpointCanary

open BanditRLProof.PolicyGradient Tests.ChainNeighborsCanary Tests.ChainRealizationCanary Tests.ChainBalanceCanary

theorem instant_stream (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1)) 0 (chainIndex 1 2) = 1 := by
  simpa using chain_unit_stream 1 P hP 0 le_rfl zero_lt_one π

theorem half_stream (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 2) = 2 := by
  linarith [chain_unit_stream 1 P hP (1/2) (by norm_num) (by norm_num) π]

theorem half_action (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (1/2) (chainIndex 1 2) =
      2 * (π (chainIndex 1 2)).real {0} := by
  linarith [chain_action_stream 1 P hP (1/2) (by norm_num) (by norm_num) π]

theorem pays_first (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    stateValue P (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (1/2) (chainIndex 1 2) = 2 := by
  simpa [Kernel.deterministic_apply,Measure.real] using half_action P hP
    (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))

theorem misses_first (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    stateValue P (Kernel.deterministic (fun _ : Fin 3 => (2:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (1/2) (chainIndex 1 2) = 0 := by
  have he := half_action P hP (Kernel.deterministic (fun _ : Fin 3 => (2:Fin 4)) (measurable_of_countable _))
  norm_num [Kernel.deterministic_apply,Measure.real,
    Pi.single_eq_of_ne (show (2:Fin 4) ≠ 0 by decide)] at he ⊢
  exact he

theorem terminal_contrast (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    let π := (Kernel.deterministic (fun _ : Fin 3 => (2:Fin 4)) (measurable_of_countable _))
    stateValue P π (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (1/2) (chainIndex 1 2) <
      stateValue P π (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 2) := by
  intro π
  rw [half_stream P hP,misses_first P hP]
  norm_num

theorem terminal_half_pay (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x))
    (π : Kernel (Fin 3) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff 1 (fun _ => 1/2)) (1/2) (chainIndex 1 2) = 1 := by
  have he := chain_terminal_step 1 P hP (fun _ => 1/2) (fun _ => by norm_num)
    (1/2) (by norm_num) (by norm_num) π
  rw [integral_const, probReal_univ,one_smul] at he
  linarith

end Tests.ChainEndpointCanary
