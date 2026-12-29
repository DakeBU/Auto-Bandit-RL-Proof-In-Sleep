import BanditRLProof.RL.ContinuationSign

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ContinuationSignCanary

theorem actual_minus_one :
    qError zeroStage (Measure.dirac ()) 2 0 (fun _ _ => ())
      (fun h _ => if h = 1 then 1 else 0) = -1 := by
  simpa using continuation_sign.2.2.2.2.1

theorem displayed_plus_one :
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
    ⟪featureBlocks u u,featureBlocks 0 u⟫ = 1 := by
  intro u
  rw [blocks_inner,inner_zero_right,zero_add,real_inner_self_eq_norm_sq]
  have h : ‖u‖ = 1 := continuation_sign.1
  rw [h,one_pow]

end Tests.ContinuationSignCanary
