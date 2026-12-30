import BanditRLProof.OnlineNormalLoss

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35, necessity on a lower-dimensional convex set.
Test the proposed ambient Hessian bound in a normal direction and disprove the necessity claim on arbitrary convex sets.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem vertical_hessian (x : (EuclideanSpace ℝ (Fin 2))) : fderiv ℝ (gradient verticalLoss) x = 0 := by
  rw [vertical_gradient]
  simp

theorem vertical_strict {a : ℝ} (ha : 0 < a) (x : (EuclideanSpace ℝ (Fin 2))) :
    inner ℝ (fderiv ℝ (gradient verticalLoss) x (planeAxis 1)) (planeAxis 1) <
      a * (inner ℝ (gradient verticalLoss x) (planeAxis 1))^2 := by
  rw [vertical_hessian,vertical_gradient]
  have hv : inner ℝ (planeAxis 1) (planeAxis 1) = 1 := vertical_unit
  dsimp only
  rw [hv]
  simpa using ha

theorem vertical_failure {a : ℝ} (ha : 0 < a) (x : (EuclideanSpace ℝ (Fin 2))) :
    ¬ ∀ u : (EuclideanSpace ℝ (Fin 2)), a * (inner ℝ (gradient verticalLoss x) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient verticalLoss) x u) u := by
  exact fun h => (not_le.mpr (vertical_strict ha x)) (h (planeAxis 1))

theorem exp_hessian_counterexample {a : ℝ} (ha : 0 < a) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (f : (EuclideanSpace ℝ (Fin 2)) → ℝ), Convex ℝ V ∧ V ⊂ Set.univ ∧
      (∃ x ∈ V, ∃ y ∈ V, x ≠ y) ∧ ContDiff ℝ 2 f ∧
      IsExpConcaveOn V a (fun x => (f x : EReal)) ∧
      ¬ (∀ x ∈ V, ∀ u : (EuclideanSpace ℝ (Fin 2)), a * (inner ℝ (gradient f x) u)^2 ≤
        inner ℝ (fderiv ℝ (gradient f) x u) u) := by
  obtain ⟨hc,hs,h0,h1,hn⟩ := horizontal_geometry
  exact ⟨horizontalSegment,verticalLoss,hc,hs,⟨0,h0,planeAxis 0,h1,hn⟩,vertical_smooth,vertical_exp_concave ha,
    fun h => vertical_failure ha 0 (h 0 h0)⟩

end BanditRL.OnlineLearning.ExpConcavity
