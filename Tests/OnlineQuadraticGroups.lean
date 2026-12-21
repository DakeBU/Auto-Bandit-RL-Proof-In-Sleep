import BanditRLProof.OnlineQuadraticGroups
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineQuadraticGroupsCanary

theorem zero_horizon (α : ℝ) (Z : ℕ → Fin 2 → ℝ) (y : ℕ → ℝ) (U : Fin 2 → ℝ) :
    groupGap 2 α Z y U 0 = 0 := by
  simp [groupGap]

theorem zero_columns (α : ℝ) (y : ℕ → ℝ) (U : Fin 2 → ℝ) (T : ℕ) :
    groupGap 2 α (fun _ => 0) y U T = 0 := by
  simp [groupGap,paired]

theorem repaired_example :
    groupGap 2 2 oneFeature (fun _ => 8) exactFit 256 ≤ 1056 := by
  have h := two_group_regret 1 (by norm_num) oneFeature (fun _ => 8) exactFit 256
    (by intro k _ j; unfold oneFeature; split <;> norm_num)
  have hq : groupExponent 2 = 2 := by
    unfold groupExponent
    push_cast
    exact max_eq_right (by linarith [Real.log_two_lt_d9])
  have hc : groupCoefficient 2 = 2 := by
    unfold groupCoefficient
    push_cast
    exact log_factor
  have hs : Real.sqrt 256 = 16 := by
    rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hq,(balanced_identity 2 1 (by decide) (by norm_num)).2.1,hc,Fin.sum_univ_two] at h
  norm_num [exactFit,Real.norm_eq_abs,hs] at h
  exact h

end Tests.OnlineQuadraticGroupsCanary
