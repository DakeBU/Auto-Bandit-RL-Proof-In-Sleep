import BanditRLProof.RL.AngleSignLaw
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleSignLawCanary

open BanditRLProof.RL.AngularLower

theorem centered_distribution :
    BanditRLProof.Exp3.FiniteActionDistribution univ (BanditRLProof.FixedRegression.signMass 0) :=
  sign_law_distribution 0 (by norm_num)

theorem positive_probability : IsProbabilityMeasure (signExperiment (1/2)) :=
  sign_law_probability _ (by norm_num)

theorem three_quarters : (signExperiment (1/2)).real {true} = 3/4 := by
  rw [sign_law_atom _ (by norm_num)]
  norm_num [BanditRLProof.FixedRegression.signMass]

theorem negative_sign : (signExperiment (-1/2)).real {false} = 3/4 := by
  rw [sign_law_atom _ (by norm_num)]
  norm_num [BanditRLProof.FixedRegression.signMass]

theorem asymmetric_mean :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment (-1/4)) = -1/4 :=
  sign_law_expectation _ (by norm_num)

end Tests.AngleSignLawCanary
