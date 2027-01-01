import BanditRLProof.RL.PrefixTransition

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.PrefixTransitionCanary

theorem ignore_history (μ : Measure Bool) [IsProbabilityMeasure μ]
    (K : Kernel Unit ℕ) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap (fun _ => ()) measurable_const).map
      (fun p => ((),p.2)) = (μ.map (fun _ => ())) ⊗ₘ K :=
  prefix_transition μ K _ measurable_const

theorem keep_second (μ : Measure (Bool × ℕ)) [IsProbabilityMeasure μ]
    (K : Kernel ℕ Bool) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap Prod.snd measurable_snd).map (fun p => (p.1.2,p.2)) =
      (μ.map Prod.snd) ⊗ₘ K :=
  prefix_transition μ K _ measurable_snd

end Tests.PrefixTransitionCanary
