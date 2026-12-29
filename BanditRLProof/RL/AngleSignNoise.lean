import BanditRLProof.RL.AngleSignLaw

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Use the range of the sign reward to control centered noise.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem sign_law_range (b : Bool) :
    BanditRLProof.FixedRegression.rewardSign b ∈ Set.Icc (-1:ℝ) 1 := by
  cases b <;> norm_num [BanditRLProof.FixedRegression.rewardSign]

theorem sign_law_center (u : ℝ) (hu : |u| ≤ 1/2) :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b - u ∂signExperiment u) = 0 := by
  letI : IsProbabilityMeasure (signExperiment u) := sign_law_probability u hu
  have hi : Integrable BanditRLProof.FixedRegression.rewardSign (signExperiment u) :=
    Integrable.of_mem_Icc (-1) 1 (measurable_of_finite _).aemeasurable
      (Filter.Eventually.of_forall sign_law_range)
  rw [integral_sub hi (integrable_const u),sign_law_expectation u hu]
  rw [integral_const,probReal_univ,one_smul,sub_self]

theorem sign_law_mgf (u : ℝ) (hu : |u| ≤ 1/2) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun b => BanditRLProof.FixedRegression.rewardSign b - u) 1 (signExperiment u) := by
  letI : IsProbabilityMeasure (signExperiment u) := sign_law_probability u hu
  have h : BanditRLProof.Concentration.intervalVarianceProxy (-1) 1 = 1 := by
    apply NNReal.eq
    norm_num [BanditRLProof.Concentration.intervalVarianceProxy,Real.norm_eq_abs]
  rw [← h]
  exact BanditRLProof.Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq
    (signExperiment u) (measurable_of_finite _).aemeasurable
    (Filter.Eventually.of_forall sign_law_range) (sign_law_expectation u hu)

end BanditRLProof.RL.AngularLower
