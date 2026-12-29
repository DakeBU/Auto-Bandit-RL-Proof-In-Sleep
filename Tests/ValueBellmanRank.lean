import BanditRLProof.RL.ValueBellmanRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ValueBellmanRankCanary

theorem mixed_integrable {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] [Nonempty F] {M : Model S A} {μ : Measure S} {H d : ℕ}
    {Q : F → ℕ → S × A → ℝ} {π : F → ℕ → S → A} (hr : vRank M μ H d Q π)
    (h : ℕ) (hh : h < H) (f g : F) :
    Integrable (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M H h (Q g)))
      (observationLaw M μ h (π f) (π g)) := by
  obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := ((value_rank M μ H d Q π).mp hr).2.2 h hh
  exact (hs f g).1

theorem no_stages {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Nonempty F] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (Q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (hp : ∀ f i, Measurable (π f i)) :
    vRank M μ 0 0 Q π := by
  apply (value_rank M μ 0 0 Q π).mpr
  exact ⟨inferInstance,fun f => ⟨hp f,fun h hh => (Nat.not_lt_zero h hh).elim⟩,
    fun h hh => (Nat.not_lt_zero h hh).elim⟩

end Tests.ValueBellmanRankCanary
