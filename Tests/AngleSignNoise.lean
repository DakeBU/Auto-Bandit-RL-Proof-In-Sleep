import BanditRLProof.RL.AngleSignNoise
import Tests.AngleSignLaw
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleSignNoiseCanary

open BanditRLProof.RL.AngularLower Tests.AngleSignLawCanary

theorem negative_support : BanditRLProof.FixedRegression.rewardSign false ∈ Set.Icc (-1:ℝ) 1 :=
  sign_law_range _

theorem noise_can_exceed_one :
    1 < |BanditRLProof.FixedRegression.rewardSign false - 1/2| := by norm_num [BanditRLProof.FixedRegression.rewardSign]

theorem centered_extreme :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b - 1/2 ∂signExperiment (1/2)) = 0 :=
  sign_law_center _ (by norm_num)

theorem extreme_mgf :
    ProbabilityTheory.HasSubgaussianMGF
      (fun b => BanditRLProof.FixedRegression.rewardSign b - 1/2) 1 (signExperiment (1/2)) :=
  sign_law_mgf _ (by norm_num)

end Tests.AngleSignNoiseCanary
