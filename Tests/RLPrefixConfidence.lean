import BanditRLProof.RL.RLPrefixConfidence
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLPrefixConfidenceCanary

theorem empty_prefix (ω : ArmRewardStream 2) (a : Fin 2) :
    armPrefixEmpiricalMean a 0 ω = 0 := by
  simp [armPrefixEmpiricalMean]

theorem first_sample (ω : ArmRewardStream 2) (a : Fin 2) :
    armPrefixEmpiricalMean a 1 ω = ω 0 a := by
  simp [armPrefixEmpiricalMean, armPrefixSum]

theorem last_prefix (ν : Kernel (Fin 2) ℝ) [IsMarkovKernel ν]
    (hb : ∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) :
    armStreamMeasure ν {ω | bookRadius 10 (1/2) 5 ≤
      |armPrefixEmpiricalMean 1 5 ω - realKernelMean ν 1|} ≤ ENNReal.ofReal (1/2) := by
  refine le_trans (measure_mono ?_)
    (all_prefixes ν hb (δ := 1/2) (by norm_num) (by norm_num) (by decide) 5)
  exact fun ω h => ⟨1, 5, by decide, le_rfl, h⟩

end Tests.RLPrefixConfidenceCanary
