import BanditRLProof.RL.FeatureBlocks

open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FeatureBlocksCanary

theorem two_plus_two (x y u v : EuclideanSpace ℝ (Fin 2)) :
    let z : EuclideanSpace ℝ (Fin 4) := featureBlocks x y
    ⟪z,featureBlocks u v⟫ = ⟪x,u⟫ + ⟪y,v⟫ :=
  blocks_inner x y u v

theorem opposite_block {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪featureBlocks x y,featureBlocks x (-y)⟫ = ‖x‖^2 - ‖y‖^2 := by
  rw [blocks_inner,inner_neg_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    sub_eq_add_neg]

end Tests.FeatureBlocksCanary
