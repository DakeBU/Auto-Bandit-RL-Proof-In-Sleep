import BanditRLProof.RL.TransitionRow

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.TransitionRowCanary

theorem first_row (M : Model Unit ℕ)
    (φ : ℕ → Unit × ℕ → EuclideanSpace ℝ (Fin 2))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 2)) (ht : normalizedTransitions M 2 φ ψ 3)
    (f : ℕ) :
    ‖∫ x, φ 0 x ∂pairLaw M (Measure.dirac ()) (fun _ _ => f) 0‖ ≤ 1 :=
  (transition_row M (Measure.dirac ()) 2 0 φ ψ 3 (fun n _ _ => n)
    (by decide) ht (fun _ _ => measurable_const)).1 f

theorem next_state (M : Model Unit Bool)
    (φ : ℕ → Unit × Bool → EuclideanSpace ℝ (Fin 2))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 2)) (ht : normalizedTransitions M 2 φ ψ 2) :
    (stateLaw M (Measure.dirac ()) (fun _ _ => true) 2).real {()} =
      ⟪∫ x, φ 1 x ∂pairLaw M (Measure.dirac ()) (fun _ _ => true) 1,ψ 1 ()⟫ :=
  (transition_row M (Measure.dirac ()) 2 1 φ ψ 2 (fun b _ _ => b)
    (by decide) ht (fun _ _ => measurable_const)).2 true ()

end Tests.TransitionRowCanary
