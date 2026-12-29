import BanditRLProof.RL.VarianceChain

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
namespace Tests.VarianceGap

theorem missing_quarter :
    (∫ s, selectionVariance shortChain coinChoice middlePay (1/2) s ∂shortChain (0,false)) = 1/4 := by
  obtain ⟨hr,_,hb,hu,_⟩ := chain_results
  have h := total_spread shortChain coinChoice hr (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (0,false)
  rw [hb,hu] at h
  linarith

end Tests.VarianceGap
