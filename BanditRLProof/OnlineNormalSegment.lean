import BanditRLProof.OnlineExpConvexity
import BanditRLProof.OnlineHalfSquare

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35, necessity on a lower-dimensional convex set.
Construct a nontrivial segment on which the second coordinate vanishes.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def planeAxis (i : Fin 2) : (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.single i (1:ℝ)

def horizontalSegment : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ (0:(EuclideanSpace ℝ (Fin 2))) (planeAxis 0)

def verticalLoss (x : (EuclideanSpace ℝ (Fin 2))) : ℝ := inner ℝ (planeAxis 1) x

theorem plane_axis_inner (i : Fin 2) (x : (EuclideanSpace ℝ (Fin 2))) : inner ℝ (planeAxis i) x = x i := by
  simpa [planeAxis] using EuclideanSpace.inner_single_left i (1:ℝ) x

theorem vertical_unit : verticalLoss (planeAxis 1) = 1 := by
  rw [verticalLoss,plane_axis_inner]
  simp [planeAxis]

theorem vertical_vanishes (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ horizontalSegment) : verticalLoss x = 0 := by
  obtain ⟨s,t,_,_,_,rfl⟩ := hx
  rw [verticalLoss,plane_axis_inner]
  simp [planeAxis]

theorem horizontal_geometry : Convex ℝ horizontalSegment ∧ horizontalSegment ⊂ Set.univ ∧ (0:(EuclideanSpace ℝ (Fin 2))) ∈ horizontalSegment ∧
    planeAxis 0 ∈ horizontalSegment ∧ (0:(EuclideanSpace ℝ (Fin 2))) ≠ planeAxis 0 := by
  refine ⟨convex_segment _ _, ⟨subset_univ _,?_⟩,left_mem_segment _ _ _,right_mem_segment _ _ _,?_⟩
  · intro h
    exact one_ne_zero (vertical_unit.symm.trans (vertical_vanishes _ (h (mem_univ _))))
  · intro h
    have he := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h
    simp [planeAxis] at he

end BanditRL.OnlineLearning.ExpConcavity
