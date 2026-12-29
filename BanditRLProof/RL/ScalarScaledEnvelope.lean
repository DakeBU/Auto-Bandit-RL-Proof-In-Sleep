import BanditRLProof.RL.ScalarRootIndex

/-!
Fixed scalar prior in the model of Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Rescale the fixed-prior charge and take its expectation.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem scaled_charge_integrable (π : Measure ℝ) [IsProbabilityMeasure π] (a δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun m : ℝ => errorCharge k (2500*δ*|m*a|)) π := by
  have hm : Measurable (fun m : ℝ => errorCharge k (2500*δ*|m*a|)) := by
    unfold errorCharge
    fun_prop
  exact (integrable_const (10000:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => charge_uniform k _ (by positivity))

theorem scaled_integrable (π : Measure ℝ) [IsProbabilityMeasure π] (a δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Integrable (scaledEnvelope a δ k) π := by
  exact (integrable_const _).add ((scaled_charge_integrable π a δ hδ k).const_mul (8/(2500*δ)))

theorem scaled_average (π : Measure ℝ) [IsProbabilityMeasure π] (a δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ∫ m, scaledEnvelope a δ k m ∂π) atTop (𝓝 (δ/2)) := by
  have he := fixed_prior_decay π (fun m => 2500*δ*|m*a|) (by fun_prop) (fun _ => by positivity)
  have hr : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_const_nhds (x := δ/2)).add hr).add (he.const_mul (8/(2500*δ)))
  rw [add_zero,mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with k
  unfold scaledEnvelope
  have hi := scaled_charge_integrable π a δ hδ k
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul]

end BanditRLProof.RL.FixedPrior
