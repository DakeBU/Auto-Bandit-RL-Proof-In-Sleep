import BanditRLProof.RL.PolicyBatch

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.PolicyBatchCanary

theorem copied {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (L : Z → ℝ)
    (hi : Integrable L ν) :
    let D := ν.map (fun z => fun _ : Fin 2 => z)
    (∫ d, batchMean L d ∂D) = ∫ z, L z ∂ν := by
  intro D
  have hd (i : Fin 2) : MeasurePreserving (Function.eval i) D ν := by
    refine ⟨measurable_pi_apply i,?_⟩
    unfold D
    rw [Measure.map_map (g := Function.eval i) (f := fun z : Z => fun _ : Fin 2 => z)
        (measurable_pi_apply i)
        (measurable_pi_lambda _ (fun _ => measurable_id))]
    exact Measure.map_id (μ := ν)
  exact (marginal_mean ν D L (by decide) hd hi).2

theorem infinite_actions (M : Model Unit ℕ) (q : ℕ → Unit × ℕ → ℝ)
    (hc : consistent 1 q (fun _ _ => 0)) :
    let π := fun (_ : ℕ) (_ : Unit) => 1
    let L := Function.uncurry (BanditRLProof.RL.BellmanRank.residual M 1 0 q)
    let ξ := observationLaw M (Measure.dirac ()) 0 π π
    Integrable L ξ →
    (∫ d, batchMean L d ∂Measure.pi (fun _ : Fin 3 => ξ)) =
      qError M (Measure.dirac ()) 1 0 π q := by
  intro π L ξ hi
  haveI : IsProbabilityMeasure ξ :=
    observation_probability M _ 0 π π (fun _ => measurable_const) measurable_const
  exact (policy_batch M _ 1 0 3 Nat.one_pos (by decide) π _ q
    (fun _ => measurable_const) hc _ (measurePreserving_eval (fun _ : Fin 3 => ξ)) hi).2

end Tests.PolicyBatchCanary
