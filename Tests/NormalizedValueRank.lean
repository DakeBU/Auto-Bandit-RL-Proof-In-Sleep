import BanditRLProof.RL.NormalizedValueRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.NormalizedValueRankCanary

theorem empty_horizon (M : Model Unit Unit) :
    valueBudgets M (Measure.dirac ()) 0 0 (fun _ : Unit => fun _ _ => 0)
      (fun _ _ _ => ()) 1 := by
  simpa using normalized_value_rank M (Measure.dirac ()) 0
    (fun _ _ => (0 : EuclideanSpace ℝ (Fin 0))) (fun _ _ => 0) 1
    (fun _ : Unit => fun _ _ => 0) (fun _ _ _ => ()) 1
    (by simp [normalizedTransitions]) (fun _ => ⟨fun _ => measurable_const,by simp⟩)
    (by simp) le_rfl (by simp)

theorem observed_integrability (M : Model Bool Unit)
    (q : ℕ → ℕ → Bool × Unit → ℝ) (π : ℕ → ℕ → Bool → Unit)
    (h : valueBudgets M (Measure.dirac true) 2 2 q π 3) (f g : ℕ) :
    Integrable (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M 2 1 (q g)))
      (observationLaw M (Measure.dirac true) 1 (π f) (π g)) :=
  h.1.2.2.1 1 (by decide) f g

end Tests.NormalizedValueRankCanary
