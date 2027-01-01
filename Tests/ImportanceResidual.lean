import BanditRLProof.RL.ImportanceResidual

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.ImportanceResidualCanary

theorem matched (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ) :
    importanceLoss M 1 0 (fun _ _ => true) q (((),true),()) =
      2 * (q 0 ((),true) - M.r 0 ((),true)) := by
  simp [importanceLoss,propensityWeight,matchMass,BanditRLProof.RL.BellmanRank.residual,predicted]

theorem misses (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ) :
    importanceLoss M 1 0 (fun _ _ => true) q (((),false),()) = 0 := by
  simp [importanceLoss,propensityWeight,matchMass]

end Tests.ImportanceResidualCanary
