import BanditRLProof.OnlinePlayModel
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlinePlayModelCanary

theorem zero_play {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q α : ℝ) (k : ℕ) :
    groupPlay q α k (0 : I → E) = 0 := by simp [groupPlay]

theorem no_change {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (k : ℕ) (X : I → E) :
    paired (0 : I → E) (groupPlay q α k X) = 0 := by simp [paired]

theorem column_square {I E : Type*} [Fintype I] [NormedAddCommGroup E] (X : I → E) :
    (blockSize 2 X)^2 = columnEnergy X := by
  unfold blockSize grouped
  rw [power_square]
  norm_num [columnEnergy,Real.rpow_two]

end Tests.OnlinePlayModelCanary
