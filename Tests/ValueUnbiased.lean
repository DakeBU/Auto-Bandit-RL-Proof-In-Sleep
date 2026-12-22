import BanditRLProof.RL.ValueUnbiased

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.ValueUnbiasedCanary

theorem target_suffices (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ)
    (hc : consistent 1 q (fun _ _ => true)) :
    Integrable (importanceLoss M 1 0 (fun _ _ => true) q)
      (explorationLaw M (Measure.dirac ()) 0 (fun _ _ => false)) := by
  haveI := observation_probability M (Measure.dirac ()) 0 (fun _ _ => false) (fun _ _ => true)
    (fun _ => measurable_const) measurable_const
  exact (value_mean M _ 1 0 Nat.one_pos _ _ q (fun _ => measurable_const) hc).1.mpr
    Integrable.of_finite

theorem same_action (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ)
    (hc : consistent 1 q (fun _ _ => ())) :
    (∫ z, importanceLoss M 1 0 (fun _ _ => ()) q z
       ∂explorationLaw M (Measure.dirac ()) 0 (fun _ _ => ())) =
      qError M (Measure.dirac ()) 1 0 (fun _ _ => ()) q := by
  let π := fun (_ : ℕ) (_ : Unit) => ()
  haveI := (exploration_measure M (Measure.dirac ()) 0 π π hc.1 (hc.1 0)).1
  have he := (value_mean M (Measure.dirac ()) 1 0 Nat.one_pos π π q hc.1 hc).2
    Integrable.of_finite
  exact he.trans (error_actions M _ 1 0 Nat.one_pos π π q hc.1 hc).2.2.symm

end Tests.ValueUnbiasedCanary
