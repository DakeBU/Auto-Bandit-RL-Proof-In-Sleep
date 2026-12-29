import BanditRLProof.RL.FeatureMeans

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FeatureMeansCanary

theorem constant_feature {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {d : ℕ} (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    (v u : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1) :
    (∫ x, table (fun _ : S × A => v.ofLp) u.ofLp x ∂ν) = ⟪v,u⟫ := by
  simpa using (feature_means ν (fun _ => v) measurable_const (fun _ => hv)).2.2 u

theorem zero_feature {S A : Type*} {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (x : S × A) :
    table (fun _ : S × A => (0 : EuclideanSpace ℝ (Fin d)).ofLp) u.ofLp x = 0 :=
  (table_inner (fun _ => 0) u x).trans (inner_zero_right _)

end Tests.FeatureMeansCanary
