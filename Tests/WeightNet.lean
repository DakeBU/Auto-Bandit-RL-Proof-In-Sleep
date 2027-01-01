import BanditRLProof.RL.WeightNet

open Set Metric
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering
open BanditRLProof.RL.UniformLoss

namespace Tests.WeightNetCanary

theorem zero_ball (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), N.Nonempty ∧ (N.card : ℝ) ≤ 1 := by
  obtain ⟨N,hn,_,_,h,_⟩ := pair_net ({0} : Set (EuclideanSpace ℝ (Fin d))) 0 1 1
    (singleton_nonempty _) le_rfl (by simp) one_pos one_pos
  exact ⟨N,hn,by simpa using h⟩

theorem outside_radius {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (hc : C.Nonempty) (h : ∀ w ∈ C, ‖w‖ ≤ 1/1000) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (N : Set _) ⊆ C ∧
      ∀ w ∈ C, ∃ u ∈ N, dist w u ≤ 1/2 := by
  obtain ⟨N,_,hn,hs,_,_⟩ := pair_net C (1/1000) 1 1 hc (by norm_num) h one_pos one_pos
  exact ⟨N,hn,by simpa using hs⟩

end Tests.WeightNetCanary
