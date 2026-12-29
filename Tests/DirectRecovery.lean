import BanditRLProof.RL.DirectRecovery
import Tests.DirectRow
import Tests.DirectResidual
import Tests.DirectKernel
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace Tests.DirectRecoveryCanary

open BanditRLProof.PolicyGradient Tests.DirectRowCanary Tests.DirectResidualCanary Tests.DirectKernelCanary

theorem realizable :
    ∃ π : Kernel Unit (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = 1/4 := by
  apply (direct_kernel_criterion (fun _ : Unit => fun _ => 1/4)).mpr
  norm_num

theorem box_not_realizable :
    ¬ ∃ π : Kernel Unit (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = ![1/8,1/2,1/2] i := by
  intro h
  have ht := ((direct_kernel_criterion (fun _ : Unit => ![1/8,1/2,1/2])).mp h ()).2
  norm_num [Fin.sum_univ_succ] at ht

theorem negative_not_realizable :
    ¬ ∃ π : Kernel Unit (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = -1 := by
  intro h
  have ht := ((direct_kernel_criterion (fun _ : Unit => fun _ => -1)).mp h ()).1 0
  norm_num at ht

theorem reconstruct_point (a : Fin 4) :
    ∃ (z : Unit → Fin 3 → ℝ) (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)),
      directKernel z hz =
        Kernel.deterministic (fun _ : Unit => a) (measurable_of_countable _) :=
  direct_kernel_recover _

theorem recover_countable (π : Kernel ℕ (Fin 4)) [IsMarkovKernel π] :
    ∃ (z : ℕ → Fin 3 → ℝ) (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)),
      directKernel z hz = π :=
  direct_kernel_recover π

theorem distinguish_tables (z w : Bool → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4))
    (hw : ∀ s, directRow (w s) ∈ stdSimplex ℝ (Fin 4)) (h : z true 1 ≠ w true 1) :
    directKernel z hz ≠ directKernel w hw := by
  intro he
  exact h (congrFun (congrFun (direct_kernel_injective z w hz hw he) true) 1)

end Tests.DirectRecoveryCanary
