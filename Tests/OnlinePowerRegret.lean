import BanditRLProof.OnlinePowerRegret
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlinePowerRegretCanary

theorem empty_prefix {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) :
    groupGap q α Z y U 0 = 0 := by simp [groupGap]

theorem zero_gap {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (y : ℕ → ℝ) (U : I → E) (T : ℕ) :
    groupGap q α (fun _ => 0) y U T = 0 := by simp [groupGap,paired]

theorem bound_at_two {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (ha : 0 < α) (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ) :
    groupGap 2 α Z y U T ≤ α * Real.sqrt T / 2 * (blockSize 2 U)^2 +
      2 / (2*α) * ∑ k ∈ range T, (blockSize 2 (Z k))^2 / Real.sqrt ((k:ℝ)+1) :=
  power_regret (Real.holderConjugate_iff.mpr (by norm_num)) le_rfl ha Z y U T

end Tests.OnlinePowerRegretCanary
