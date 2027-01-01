import BanditRLProof.RL.ErrorEstimates

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.ErrorEstimatesCanary

theorem two_expectations :
    ∃ (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ) (π ρ : ℕ → Unit → Bool),
      consistent 1 q ρ ∧
      (∫ d, batchMean (importanceLoss M 1 0 ρ q) d
        ∂Measure.pi (fun _ : Fin 2 => explorationLaw M (Measure.dirac ()) 0 π)) = 1 ∧
      (∫ d, batchMean (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M 1 0 q)) d
        ∂Measure.pi (fun _ : Fin 2 => observationLaw M (Measure.dirac ()) 0 π π)) = 0 := by
  let M : Model Unit Bool :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }
  let q := fun (_ : ℕ) (x : Unit × Bool) => if x.2 then (1:ℝ) else 0
  let π := fun (_ : ℕ) (_ : Unit) => false
  let ρ := fun (_ : ℕ) (_ : Unit) => true
  have hc : consistent 1 q ρ := by
    refine ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_of_finite _,?_⟩⟩
    intro s a
    cases a <;> norm_num [q,ρ]
  have hp : ∀ i, Measurable (π i) := fun _ => measurable_const
  haveI := observation_probability M (Measure.dirac ()) 0 π π hp (hp 0)
  haveI := observation_probability M (Measure.dirac ()) 0 π ρ hp (hc.1 0)
  obtain ⟨hu,hv⟩ := error_estimates M (Measure.dirac ()) 1 0 2 Nat.one_pos (by decide) π ρ q hp hc
  refine ⟨M,q,π,ρ,hc,?_,?_⟩
  · rw [(hv Integrable.of_finite).2]
    simp [vError,stateLaw,stepMean,BanditRLProof.RL.BellmanRank.residual,predicted,q,ρ,M]
  · rw [(hu Integrable.of_finite).2,(error_actions M _ 1 0 Nat.one_pos π ρ q hp hc).2.1]
    simp [stateLaw,stepMean,BanditRLProof.RL.BellmanRank.residual,predicted,q,π,M]

theorem batch_zero (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ) :
    batchMean (importanceLoss M 1 0 (fun _ _ => false) q)
      (fun _ : Fin 4 => (((),true),())) = 0 := by
  simp [batchMean,importanceLoss,propensityWeight,matchMass]

end Tests.ErrorEstimatesCanary
