import BanditRLProof.RL.SuccessorFeatures

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SuccessorFeaturesCanary

theorem zero_vector (M : Model Unit Unit) (h : ℕ) :
    ‖∫ _s, (0 : EuclideanSpace ℝ (Fin 2))
        ∂stateLaw M (Measure.dirac ()) (fun _ _ => ()) (h+1)‖ ≤ 1 :=
  (successor_features M (Measure.dirac ()) (fun _ _ => ()) h
    (fun _ => (0 : EuclideanSpace ℝ (Fin 2))) (fun _ => measurable_const)
    measurable_const (by simp)).1

theorem constant_unit (ψ : EuclideanSpace ℝ (Fin 2)) (h : ‖ψ‖ ≤ 1) :
    Integrable (fun _ : Unit => ψ) (Measure.dirac ()) :=
  feature_integrable _ measurable_const (fun _ => h) _

end Tests.SuccessorFeaturesCanary
