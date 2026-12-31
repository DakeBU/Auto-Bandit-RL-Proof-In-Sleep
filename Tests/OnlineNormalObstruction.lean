import BanditRLProof.OnlineNormalObstruction

namespace Tests.OnlineNormalObstructionCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_vertical_hessian_origin : fderiv ℝ (gradient verticalLoss) 0 = 0 := vertical_hessian 0

theorem verify_vertical_hessian_tip : fderiv ℝ (gradient verticalLoss) (planeAxis 0) = 0 := vertical_hessian _

theorem verify_vertical_strict_unit (x : (EuclideanSpace ℝ (Fin 2))) :
    inner ℝ (fderiv ℝ (gradient verticalLoss) x (planeAxis 1)) (planeAxis 1) <
      (1:ℝ) * (inner ℝ (gradient verticalLoss x) (planeAxis 1))^2 :=
  vertical_strict (by norm_num : (0:ℝ) < 1) x

theorem verify_vertical_strict_double (x : (EuclideanSpace ℝ (Fin 2))) :
    inner ℝ (fderiv ℝ (gradient verticalLoss) x (planeAxis 1)) (planeAxis 1) <
      (2:ℝ) * (inner ℝ (gradient verticalLoss x) (planeAxis 1))^2 :=
  vertical_strict (by norm_num : (0:ℝ) < 2) x

theorem verify_vertical_failure_unit (x : (EuclideanSpace ℝ (Fin 2))) :
    ¬ ∀ u : (EuclideanSpace ℝ (Fin 2)), (1:ℝ) * (inner ℝ (gradient verticalLoss x) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient verticalLoss) x u) u :=
  vertical_failure (by norm_num : (0:ℝ) < 1) x

theorem verify_vertical_failure_double (x : (EuclideanSpace ℝ (Fin 2))) :
    ¬ ∀ u : (EuclideanSpace ℝ (Fin 2)), (2:ℝ) * (inner ℝ (gradient verticalLoss x) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient verticalLoss) x u) u :=
  vertical_failure (by norm_num : (0:ℝ) < 2) x

theorem verify_exp_hessian_counterexample_unit :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (f : (EuclideanSpace ℝ (Fin 2)) → ℝ), Convex ℝ V ∧ V ⊂ Set.univ ∧
      (∃ x ∈ V, ∃ y ∈ V, x ≠ y) ∧ ContDiff ℝ 2 f ∧
      IsExpConcaveOn V (1:ℝ) (fun x => (f x : EReal)) ∧
      ¬ (∀ x ∈ V, ∀ u : (EuclideanSpace ℝ (Fin 2)), (1:ℝ) * (inner ℝ (gradient f x) u)^2 ≤
        inner ℝ (fderiv ℝ (gradient f) x u) u) :=
  exp_hessian_counterexample (by norm_num : (0:ℝ) < 1)

theorem verify_exp_hessian_counterexample_double :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (f : (EuclideanSpace ℝ (Fin 2)) → ℝ), Convex ℝ V ∧ V ⊂ Set.univ ∧
      (∃ x ∈ V, ∃ y ∈ V, x ≠ y) ∧ ContDiff ℝ 2 f ∧
      IsExpConcaveOn V (2:ℝ) (fun x => (f x : EReal)) ∧
      ¬ (∀ x ∈ V, ∀ u : (EuclideanSpace ℝ (Fin 2)), (2:ℝ) * (inner ℝ (gradient f x) u)^2 ≤
        inner ℝ (fderiv ℝ (gradient f) x u) u) :=
  exp_hessian_counterexample (by norm_num : (0:ℝ) < 2)

end Tests.OnlineNormalObstructionCanary
