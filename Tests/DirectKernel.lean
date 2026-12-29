import BanditRLProof.RL.DirectKernel
import Tests.DirectRow
import Tests.DirectResidual
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace Tests.DirectKernelCanary

open BanditRLProof.PolicyGradient Tests.DirectRowCanary Tests.DirectResidualCanary

def pureLast (_ : Bool) (_ : Fin 3) : ℝ := 0

theorem pure_valid (s : Bool) :
    directRow (pureLast s) ∈ stdSimplex ℝ (Fin 4) := by
  simp [direct_valid,pureLast]

theorem pure_markov : IsMarkovKernel (directKernel pureLast pure_valid) :=
  direct_kernel_markov _ _

theorem pure_first (s : Bool) : (directKernel pureLast pure_valid s).real {0} = 0 :=
  direct_first_mass _ _ s

theorem pure_last_mass (s : Bool) :
    (directKernel pureLast pure_valid s).real {Fin.last 3} = 1 := by
  rw [direct_kernel_mass,direct_residual]
  simp [pureLast]

theorem pure_third :
    (directKernel pureLast pure_valid false).real {(2:Fin 4)} = 0 := by
  rw [direct_kernel_mass]
  exact direct_free _ (2:Fin 3)

theorem mix_valid (s : Unit) :
    directRow ((fun _ : Unit => fun _ : Fin 3 => (1:ℝ)/8) s) ∈ stdSimplex ℝ (Fin 4) := by
  rw [direct_valid]
  norm_num

theorem mix_last :
    (directKernel (fun _ : Unit => fun _ : Fin 3 => (1:ℝ)/8) mix_valid ()).real {Fin.last 3} = 5/8 := by
  rw [direct_kernel_mass,direct_residual]
  norm_num

end Tests.DirectKernelCanary
