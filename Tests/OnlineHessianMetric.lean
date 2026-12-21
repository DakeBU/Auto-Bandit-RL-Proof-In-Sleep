import BanditRLProof.OnlineHessianMetric

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineHessianMetricCanary

theorem shifted_metric (z : ℝ) : normLaw (hessianSize (fderiv ℝ (gradient splitPenalty) z)) :=
  (local_metric _ _ isOpen_univ split_curved.1.differentiableOn z (mem_univ _)
    (split_curved.2.1 z) (split_curved.2.2 z).2).2.2.1

theorem zero_form : ¬ normLaw (hessianSize (0 : ℝ →L[ℝ] ℝ)) := by
  intro h
  exact one_ne_zero ((h.2.1 1).mp (by simp [hessianSize]))

end Tests.OnlineHessianMetricCanary
