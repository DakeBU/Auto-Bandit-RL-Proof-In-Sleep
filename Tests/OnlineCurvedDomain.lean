import BanditRLProof.OnlineCurvedDomain
import Tests.OnlineCurvedStep
import Tests.OnlineCurvedRegret
import Tests.OnlineHarmonicRegret
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedDomainCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineCurvedStepCanary Tests.OnlineCurvedRegretCanary Tests.OnlineHarmonicRegretCanary

theorem neighborhood_rate (T : ℕ) (ht : 0 < T) :
    regret board stepTwo sampleLoss 1 doubled 0 T ≤ 9/4 * (1 + Real.log T) := by
  have h := corollary_4_8 board 2 (by norm_num) sampleLoss 1 doubled T ⟨by norm_num,le_rfl⟩
    (fun _ _ => sq_valid) (fun _ _ => sq_curvature) (prefix_legal T) 3
    (fun _ _ => sq_open) ht 0 ⟨le_rfl,by norm_num⟩
  norm_num at h
  exact h

theorem board_diameter (x y : ℝ) (hx : x ∈ board.carrier) (hy : y ∈ board.carrier) :
    ‖x-y‖ ≤ 3 := by
  have h := (remark_4_9 board sqCost sq_valid 2 (by norm_num) sq_curvature 3 sq_open).1 x hx y hy
  norm_num at h
  exact h

theorem board_bounded : Bornology.IsBounded board.carrier :=
  (remark_4_9 board sqCost sq_valid 2 (by norm_num) sq_curvature 3 sq_open).2

def onePoint : Domain (E := ℝ) :=
  ⟨{0},singleton_nonempty _,isClosed_singleton,convex_singleton _⟩

theorem point_modulus (μ : ℝ) :
    curvature (fun _ => (0 : EReal)) onePoint.carrier μ := by
  refine ⟨onePoint.convex,?_⟩
  intro x hx y hy a ha hb
  change x = (0:ℝ) at hx
  change y = (0:ℝ) at hy
  simp [hx,hy]

theorem diameter_zero (μ : ℝ) (hm : 0 < μ) :
    ∀ x ∈ onePoint.carrier, ∀ y ∈ onePoint.carrier, ‖x-y‖ ≤ 0 := by
  have hf : BanditRL.OnlineSubgradientDescent.SubdifferentiableOn onePoint
      (fun _ => (0:EReal)) := by
    refine ⟨⟨fun _ => by simp,0,0,by simp⟩,fun x _ => ⟨0,?_⟩⟩
    intro y
    simp
  have hs : SourceLipschitzOn (fun _ : ℝ => (0:EReal)) univ 0 := by
    refine ⟨fun _ _ => ⟨0,by simp⟩,?_⟩
    simp
  simpa using (remark_4_9 onePoint (fun _ => 0) hf μ hm (point_modulus μ) 0
    ⟨univ,isOpen_univ,subset_univ _,hs⟩).1

end Tests.OnlineCurvedDomainCanary
