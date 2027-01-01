import BanditRLProof.RL.PairedError

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PairedErrorCanary

theorem equal_parameters (M : Model Unit Unit) (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (ψ : Unit → EuclideanSpace ℝ (Fin 1)) (θ w : ℕ → EuclideanSpace ℝ (Fin 1))
    (hp : ∀ z, ‖φ z‖ ≤ 1) (hs : ∀ s, ‖ψ s‖ ≤ 1)
    (ho : pairedScores 3 φ ψ (atStage M 3) θ w) :
    qError M (Measure.dirac ()) 3 1 (fun _ _ => ()) (atStage M 3) = 0 := by
  have h := (paired_error M (Measure.dirac ()) 3 φ ψ (atStage M 3) θ w θ w
    (fun _ _ => ()) (measurable_of_countable _) hp (measurable_of_countable _) hs ho ho
    (fun _ => measurable_const) 1 (by decide)).2
  rw [h,blocks_inner]
  simp

theorem subtract_successor {d : ℕ} (x y a b : EuclideanSpace ℝ (Fin d)) :
    ⟪featureBlocks x y,featureBlocks a (-b)⟫ = ⟪x,a⟫ - ⟪y,b⟫ := by
  rw [blocks_inner,inner_neg_right,sub_eq_add_neg]

end Tests.PairedErrorCanary
