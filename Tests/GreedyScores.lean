import BanditRLProof.RL.GreedyScores

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.GreedyScoresCanary

theorem terminal {S A : Type*} (H : ℕ) (q : ℕ → S × A → ℝ) (s : S) :
    predicted H q H s = 0 := by simp [predicted]

theorem tied {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {H : ℕ} {q : ℕ → S × A → ℝ} {π ρ : ℕ → S → A}
    (hp : consistent H q π) (hr : consistent H q ρ)
    (h : ℕ) (hh : h < H) (s : S) :
    q h (s,π h s) = q h (s,ρ h s) :=
  (predicted_greedy hp h hh s).symm.trans (predicted_greedy hr h hh s)

end Tests.GreedyScoresCanary
