import BanditRLProof.RL.ActionBellmanRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ActionBellmanRankCanary

theorem pair_integrable {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] [Nonempty F] {M : Model S A} {μ : Measure S} {H d : ℕ}
    {Q : F → ℕ → S × A → ℝ} {π : F → ℕ → S → A} (hr : qRank M μ H d Q π)
    (h : ℕ) (hh : h < H) (f g : F) :
    Integrable (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M H h (Q g)))
      (pairLaw M μ (π f) h ⊗ₘ M.P h) := by
  obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := ((action_rank M μ H d Q π).mp hr).2.2 h hh
  exact (hs f g).1

theorem q_zero {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : Model S A} {μ : Measure S} {H : ℕ}
    {Q : F → ℕ → S × A → ℝ} {π : F → ℕ → S → A} (hr : qRank M μ H 0 Q π)
    (h : ℕ) (hh : h < H) (f g : F) :
    qError M μ H h (π f) (Q g) = 0 := by
  obtain ⟨X,W,B,C,hf⟩ := hr.2.2.2 h hh
  exact (hf.2.2.2.2 f g).trans (by rw [Subsingleton.elim (W g) 0,inner_zero_right])

end Tests.ActionBellmanRankCanary
