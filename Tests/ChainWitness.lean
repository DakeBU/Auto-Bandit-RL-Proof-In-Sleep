import BanditRLProof.RL.ChainWitness
import Tests.ChainNeighbors
import Tests.ChainRealization
import Tests.ChainBalance
import Tests.ChainEndpoint
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainWitnessCanary

open BanditRLProof.PolicyGradient Tests.ChainNeighborsCanary Tests.ChainRealizationCanary Tests.ChainBalanceCanary Tests.ChainEndpointCanary

theorem right_terminal_two (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    stateValue P (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 2) = 2 := by
  have he := chain_right_end 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) rfl
  norm_num at he ⊢
  exact he

theorem right_middle_one (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    stateValue P (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 1) = 1 := by
  have he := chain_right_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) 1 le_rfl
  dsimp only at he
  rw [he,right_terminal_two P hP]
  norm_num

theorem right_origin_half (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    stateValue P (Kernel.deterministic (fun _ : Fin 3 => (0:Fin 4)) (measurable_of_countable _))
      (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 0) = 1/2 := by
  have he := chain_right_step 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) 0 (by decide)
  dsimp only at he
  rw [he,right_middle_one P hP,mul_one]

theorem optimal_half (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    (1:ℝ)/2 ≤ topV P (chainPayoff 1 (fun _ => 1)) (1/2) (chainIndex 1 0) := by
  obtain ⟨D,h,hT,hJ⟩ := chain_right_comparator 1 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) rfl
  rw [h 0 (by decide),h 1 le_rfl,hT] at hJ
  norm_num at hJ ⊢
  exact hJ

theorem caption_half (P : Kernel (Fin 3 × Fin 4) (Fin 3)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 1 x)) :
    (1:ℝ)/2 ≤ topV P (chainPayoff 1 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (1/2) (chainIndex 1 0) := by
  obtain ⟨D,h,hT,hJ⟩ := chain_right_comparator 1 P hP (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)
    (fun a => by by_cases ha : a = 0 <;> simp [ha]) (1/2) (by norm_num) (by norm_num) rfl
  rw [h 0 (by decide),h 1 le_rfl,hT] at hJ
  norm_num at hJ ⊢
  exact hJ

theorem no_interior_positive
    (P : Kernel (Fin 2 × Fin 4) (Fin 2)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 0 x)) :
    1 ≤ topV P (chainPayoff 0 (fun _ => 1)) (1/2) (chainIndex 0 0) := by
  obtain ⟨D,h,hT,hJ⟩ := chain_right_comparator 0 P hP (fun _ => 1) (by simp) (1/2) (by norm_num) (by norm_num) rfl
  rw [h 0 le_rfl,hT] at hJ
  norm_num at hJ
  exact hJ

end Tests.ChainWitnessCanary
