import BanditRLProof.RL.TransitionDimension

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.TransitionDimensionCanary

theorem positive_from_one_step {d : ℕ} (M : Model Unit Bool)
    (φ : ℕ → Unit × Bool → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin d))
    (ht : normalizedTransitions M 1 φ ψ 1) : 0 < d :=
  transition_dimension M 1 φ ψ 1 Nat.one_pos ht

theorem impossible_zero (M : Model Unit Unit) :
    ¬ normalizedTransitions (d := 0) M 2 (fun _ _ => 0) (fun _ _ => 0) 1 := by
  intro h
  exact Nat.lt_irrefl 0 (transition_dimension M 2 _ _ _ (by decide) h)

end Tests.TransitionDimensionCanary
