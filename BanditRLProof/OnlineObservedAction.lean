import BanditRLProof.OnlineTwinBowl

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 60-61.
Translate the quadratic example after seeing a prediction and show how descent can fail on every round.
-/

open Finset

noncomputable section

namespace BanditRL.OnlineConvex

def shiftedBowl (x z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  twinBowl (z - x + !₂[1,0])

theorem shifted_convex (x : EuclideanSpace ℝ (Fin 2)) : ConvexOn ℝ Set.univ (shiftedBowl x) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  unfold shiftedBowl
  have e : (a • z + b • w) - x + !₂[1,0] =
      a • (z - x + !₂[1,0]) + b • (w - x + !₂[1,0]) := by
    rw [show b=1-a by linarith]
    module
  rw [e]
  exact bowl_convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem shifted_support (x : EuclideanSpace ℝ (Fin 2)) :
    !₂[(2:ℝ),2] ∈ SourceSubdifferential (fun z => (shiftedBowl x z : EReal)) x := by
  intro z
  have h := bowl_support (z - x + !₂[1,0])
  rw [add_sub_cancel_right] at h
  simpa only [shiftedBowl, sub_self,zero_add] using h

theorem observed_action_failure (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ, ∀ t : ℕ,
      ConvexOn ℝ Set.univ (f t) ∧
      !₂[(2:ℝ),2] ∈ SourceSubdifferential (fun z => (f t z : EReal)) (x t) ∧
      (∃ z, f t z < f t (x t)) ∧
      ∀ η : ℝ, 0 < η → f t (x t) < f t (x t - η • !₂[2,2]) := by
  refine ⟨fun t => shiftedBowl (x t),fun t => ⟨shifted_convex _,shifted_support _,?_,?_⟩⟩
  · refine ⟨x t - !₂[1,0],?_⟩
    have e : x t - !₂[1,0] - x t + !₂[1,0] = 0 := by abel
    simpa only [shiftedBowl,e,sub_self,zero_add] using figure_6_2.2.2.1
  · intro η hη
    have e : x t - η • !₂[2,2] - x t + !₂[1,0] = !₂[1,0] - η • !₂[2,2] := by abel
    simpa only [shiftedBowl,e,sub_self,zero_add] using figure_6_2.2.2.2 η hη

end BanditRL.OnlineConvex
