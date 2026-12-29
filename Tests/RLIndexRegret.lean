import BanditRLProof.RL.RLIndexRegret
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLIndexRegretCanary

theorem one_arm (μ : Fin 1 → ℝ) (T : ℕ) (δ : ℝ) :
    indexLimit T δ μ = 2 := by
  have hz : ∀ a : Fin 1, realMeanGap μ a = 0 := by
    intro a
    rw [realMeanGap, sub_eq_zero]
    exact le_antisymm (ciSup_le fun b => le_of_eq (congrArg μ (Subsingleton.elim b a)))
      (le_ciSup (f := μ) (by simp) a)
  rw [indexLimit, show gapCharge T δ μ = 0 by simp [gapCharge, hz],
    min_eq_right (by positivity)]
  norm_num

theorem two_arms {T : ℕ} (ht : 2 ≤ T) (μ : Fin 2 → ℝ) :
    indexLimit T (1/2) μ ≤ rateLimit T (1/2) μ :=
  rate_compare μ (by decide) ht (by norm_num) (by norm_num)

theorem rate_instance (ν : Kernel (Fin 2) ℝ) [IsMarkovKernel ν]
    (hb : ∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) :
    armStreamMeasure ν {ω | rateLimit 35 (1/2) (realKernelMean ν) <
      realKernelRegret ν (ucbRun (by decide) 35 (1/2) ω) 35} ≤ ENNReal.ofReal (1/2) :=
  rate_regret ν hb (by decide) (by decide : 2 ≤ 35) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) _ (run_policy _ _ _)

end Tests.RLIndexRegretCanary
