import BanditRLProof.RL.RealizedRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.RealizedRankCanary

theorem shifted_value {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {M : Model S A} {μ : Measure S} {H d : ℕ}
    {Q : F → ℕ → S × A → ℝ} {π : F → ℕ → S → A}
    (z : F) (he : realizes M H (Q z)) (hr : vRank M μ H d Q π)
    (h : ℕ) (hh : h < H) :
    ∃ (X U : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ), U z = 0 ∧
      factors (fun f g => vError M μ H h (π f) (π g) (Q g)) X U B C := by
  obtain ⟨B,C,_,_,hs⟩ := (realized_rank M μ H d Q π z he).1 hr
  obtain ⟨X,W,_,hz,hf⟩ := hs h hh
  exact ⟨X,recenter W z,B,2*C,hz,hf⟩

theorem shifted_action {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {M : Model S A} {μ : Measure S} {H d : ℕ}
    {Q : F → ℕ → S × A → ℝ} {π : F → ℕ → S → A}
    (z : F) (he : realizes M H (Q z)) (hr : qRank M μ H d Q π)
    (h : ℕ) (hh : h < H) :
    ∃ (X U : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ), U z = 0 ∧
      factors (fun f g => qError M μ H h (π f) (Q g)) X U B C := by
  obtain ⟨B,C,_,_,hs⟩ := (realized_rank M μ H d Q π z he).2 hr
  obtain ⟨X,W,_,hz,hf⟩ := hs h hh
  exact ⟨X,recenter W z,B,2*C,hz,hf⟩

end Tests.RealizedRankCanary
