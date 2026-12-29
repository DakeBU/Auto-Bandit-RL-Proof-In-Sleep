import BanditRLProof.RL.TieOverfit

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL
open BanditRLProof.RL.UniformLoss

namespace Tests.TieOverfitCanary

theorem selected :
    vLoss (tieFeature 2) (fun _ _ => 1) (tiePolicy 2 (fun _ => true)) 0 0 (0,true,0) = -2 := by
  rw [tie_loss]
  simp [tiePolicy]

theorem unselected :
    vLoss (tieFeature 2) (fun _ _ => 1) (tiePolicy 2 (fun _ => true)) 0 0 (0,false,0) = 0 := by
  rw [tie_loss,if_neg]
  decide

end Tests.TieOverfitCanary
