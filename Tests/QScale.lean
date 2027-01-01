import BanditRLProof.RL.QScale

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.QScaleCanary

theorem large_constant :
    ∃ W p : ℝ, 0 < W ∧ 0 < p ∧ p < 1 ∧
      1000 * Real.sqrt (Real.log (1+W) + Real.log (1/p)) < 1/2 :=
  shrinking_radius 1000 (by norm_num)

theorem small_constant :
    ∃ W p : ℝ, 0 < W ∧ 0 < p ∧ p < 1 ∧
      (1/2) * Real.sqrt (Real.log (1+W) + Real.log (1/p)) < 1/2 :=
  shrinking_radius _ (by norm_num)

end Tests.QScaleCanary
