import BanditRLProof.OnlineBalancedRegret
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineBalancedRegretCanary

theorem replay_witness :
    groupGap (groupExponent 2) (balancedScale 2 1) oneFeature (fun _ => 8) exactFit 256 ≤
      1056 := by
  have h := tuned_regret (n := 2) (L := 1) (by decide) (by norm_num)
    oneFeature (fun _ => 8) exactFit 256 (by intro k _ i; unfold oneFeature; split <;> norm_num)
  have hc : groupCoefficient 2 = 2 := by
    unfold groupCoefficient
    push_cast
    exact log_factor
  have hs : Real.sqrt 256 = 16 := by
    rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [columnSum,exactFit,Fin.sum_univ_two,Real.norm_eq_abs,hc,hs] at h
  exact h

theorem three_groups {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : ℕ → Fin 3 → E) (y : ℕ → ℝ) (U : Fin 3 → E) (T : ℕ)
    (hz : ∀ k < T, ∀ i, ‖Z k i‖ ≤ 1) :
    groupGap (groupExponent 3) (balancedScale 3 1) Z y U T ≤
      groupCoefficient 3 * ((columnSum U)^2 / 2 + 1) * Real.sqrt T := by
  simpa only [one_mul] using tuned_regret (n := 3) (L := 1) (by decide)
    (by norm_num) Z y U T hz

theorem empty_sum {E : Type*} [NormedAddCommGroup E] (X : Fin 0 → E) :
    columnSum X = 0 := by simp [columnSum]

end Tests.OnlineBalancedRegretCanary
