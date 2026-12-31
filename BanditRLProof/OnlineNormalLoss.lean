import BanditRLProof.OnlineNormalSegment

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35, necessity on a lower-dimensional convex set.
Prove that a smooth coordinate loss has constant exponential weight on the segment and a nonzero ambient gradient.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem vertical_smooth : ContDiff ℝ 2 verticalLoss := by
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planeAxis 1)).contDiff

theorem vertical_weight (a : ℝ) (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ horizontalSegment) :
    expWeight a (verticalLoss x : EReal) = 1 := by
  rw [exp_weight_real, vertical_vanishes x hx, mul_zero, Real.exp_zero]

theorem vertical_exp_concave {a : ℝ} (ha : 0 < a) :
    IsExpConcaveOn horizontalSegment a (fun x => (verticalLoss x : EReal)) := by
  refine ⟨ha,fun x => EReal.coe_ne_bot _,horizontal_geometry.1,?_⟩
  intro x hx y hy u v hu hv huv
  dsimp only
  rw [vertical_weight a x hx,vertical_weight a y hy,vertical_weight a _ (horizontal_geometry.1 hx hy hu hv huv)]
  simp [huv]

theorem vertical_gradient : gradient verticalLoss = fun _ => planeAxis 1 := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planeAxis 1)).hasFDerivAt

end BanditRL.OnlineLearning.ExpConcavity
