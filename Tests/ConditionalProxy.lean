import BanditRLProof.RL.ConditionalProxy

open MeasureTheory ProbabilityTheory Set BanditRLProof.OFUL
open BanditRLProof.RL.UniformNoise

namespace Tests.ConditionalProxyCanary

theorem zero_proxy_test {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) :
    HasCondSubgaussianMGF (F 0) (F.le 0) 0 (constantSquaredVarianceProxy 2 0) μ :=
  conditional_proxy μ F 0 0 2 (by norm_num) stronglyMeasurable_const
    (by rw [condExp_zero]) (Filter.Eventually.of_forall fun _ => by norm_num)

theorem centered_unit {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (X : Ω → ℝ) (hm : StronglyMeasurable[F 1] X)
    (hz : μ[X | F 0] =ᵐ[μ] 0) (hb : ∀ w, |X w| ≤ 1) :
    HasCondSubgaussianMGF (F 0) (F.le 0) X (constantSquaredVarianceProxy 1 0) μ :=
  conditional_proxy μ F 0 X 1 one_pos hm hz (Filter.Eventually.of_forall hb)

end Tests.ConditionalProxyCanary
