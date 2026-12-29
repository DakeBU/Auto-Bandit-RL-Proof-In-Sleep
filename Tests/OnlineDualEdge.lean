import BanditRLProof.OnlineDualEdge

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualEdgeCanary

theorem finite_unsupported_origin :
    edgeCost 0 = 0 ∧ ¬(SourceSubdifferential edgeCost 0).Nonempty := by
  obtain ⟨_,_,_,_,_,_,h,_,_⟩ := edge_counterexample
  exact ⟨by norm_num [edgeCost],h⟩

theorem smooth_without_convex_carrier :
    smoothConjugate (fun x => ‖x‖) edgeCost 1 ∧
    ¬supportCurvature (fun x => ‖x‖) edgeCost 1 := by
  obtain ⟨_,_,_,_,s,_,_,_,n⟩ := edge_counterexample
  exact ⟨s,n⟩

end Tests.OnlineDualEdgeCanary
