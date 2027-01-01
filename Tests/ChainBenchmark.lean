import BanditRLProof.RL.ChainBenchmark
import Tests.ChainCandidate
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainBenchmarkCanary

open BanditRLProof.PolicyGradient Tests.ChainCandidateCanary

theorem benchmark_four (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x)) :
    5/8 ≤ topV P (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) := by
  have he := chain_optimum_bound 4 (by decide) P hP (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)
    (fun a => by by_cases ha : a = 0 <;> simp [ha]) rfl
  norm_num at he ⊢
  exact he

theorem benchmark_unit (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x)) :
    5/8 ≤ topV P (chainPayoff 4 (fun _ => 1)) (chainDiscount 4) (chainIndex 4 0) := by
  have he := chain_optimum_bound 4 (by decide) P hP (fun _ => 1) (by simp) rfl
  norm_num at he ⊢
  exact he

theorem gap_positive (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x))
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < 4, (π (chainIndex 4 (j+1))).real {0} ≤ 1/4) :
    205/648 ≤ topV P (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) -
      stateValue P π (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) := by
  have he := chain_stationary_gap 4 (by decide) P hP (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)
    (fun a => by by_cases ha : a = 0 <;> simp [ha]) rfl π hp
  norm_num at he ⊢
  exact he

theorem strict_gap (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x))
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < 4, (π (chainIndex 4 (j+1))).real {0} ≤ 1/4) :
    stateValue P π (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) <
      topV P (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) := by
  linarith [gap_positive P hP π hp]

theorem deterministic_back (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x)) :
    let π := Kernel.deterministic (fun _ : Fin 6 => (2:Fin 4)) (measurable_of_countable _)
    205/648 ≤ topV P (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) -
      stateValue P π (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) := by
  intro π
  apply gap_positive P hP π
  intro j _
  norm_num [π,Kernel.deterministic_apply,Measure.real,
    Pi.single_eq_of_ne (show (2:Fin 4) ≠ 0 by decide)]

theorem short_gap_bound :
    ((3:ℝ)+1)/8 - ((3:ℝ)+1)^2/3^3 < 0 := by
  norm_num

end Tests.ChainBenchmarkCanary
