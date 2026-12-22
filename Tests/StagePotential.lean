import BanditRLProof.RL.StagePotential

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.StagePotentialCanary

theorem stage_zero (x : ℕ → EuclideanSpace ℝ (Fin 1)) :
    let V := regularizedPrefixFeatureGram 1 (fun i => (x i).ofLp)
    Real.log ((V 0).det / (V 0).det) = 0 := by
  intro V
  have h := (stage_potential 1 2 x 0 Nat.one_pos zero_lt_one (by simp)).1
  rw [← h,Finset.sum_range_zero]

theorem single_cost (x : ℕ → EuclideanSpace ℝ (Fin 1)) (h : ‖x 0‖ ≤ 1) :
    Real.log (1 + (widthAt 1 (fun i => (x i).ofLp) 0)^2) ≤ Real.log 2 := by
  obtain ⟨he,hb⟩ := stage_potential 1 1 x 1 Nat.one_pos zero_lt_one
    (by intro i hi; rwa [Nat.lt_one_iff.mp hi])
  have h' := he.le.trans hb
  norm_num [logCost] at h'
  exact h'

end Tests.StagePotentialCanary
