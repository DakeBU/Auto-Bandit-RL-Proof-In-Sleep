import BanditRLProof.RL.DirectResidual

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use the shared mass constructor to represent feasible coordinates by a Markov kernel and recover its exact singleton probabilities.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace BanditRLProof.PolicyGradient

def directKernel {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)) : Kernel S (Fin 4) :=
  Kernel.ofFunOfCountable fun s => (allocationOfWeights (directRow (z s)) (hz s)).toMeasure

theorem direct_kernel_markov {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)) :
    IsMarkovKernel (directKernel z hz) := by
  constructor
  intro s
  change IsProbabilityMeasure (allocationOfWeights (directRow (z s)) (hz s)).toMeasure
  infer_instance

theorem direct_kernel_mass {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)) (s : S) (a : Fin 4) :
    (directKernel z hz s).real {a} = directRow (z s) a := by
  change ((allocationOfWeights (directRow (z s)) (hz s)).toMeasure {a}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact allocationOfWeights_mass _ _ _

theorem direct_first_mass {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)) (s : S) :
    (directKernel z hz s).real {0} = z s 0 := by
  rw [direct_kernel_mass]
  exact direct_free _ (0:Fin 3)

end BanditRLProof.PolicyGradient
