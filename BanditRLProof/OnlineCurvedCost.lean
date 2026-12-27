import BanditRLProof.OnlineLossCharges

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8, Definition 4.26 and Problem 4.3, pp. 37–38, 43–45, 49.
Separate the constant at zero comparator cost and derive an explicit logarithmic coefficient for costs at least one.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def curvedLogBound (μ s G M : ℝ) : ℝ :=
  G^2/μ * (1 + Real.log (1 + 2*s/μ) + Real.log (1+M)) + 1

theorem curved_log_cost (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (G M : ℝ) (hM : 0 ≤ M)
    (T : ℕ) (c z : ℕ → ℝ) (hz : ∀ t < T, 0 ≤ z t)
    (hg : ∀ t < T, c t ^ 2 ≤ G^2) (he : ∀ t < T, c t ^ 2 ≤ 2*s*z t)
    (hr : (∑ t ∈ range T, z t) - M ≤ (∑ t ∈ range T, c t ^ 2 / (2*μ*((t:ℝ)+1)))) :
    (∑ t ∈ range T, z t) - M ≤ curvedLogBound μ s G M := by
  have hl := Real.log_nonneg (loss_boundary_one μ s hm hs M hM)
  have v := hr.trans (split_harmonic_cost μ s hm hs G M hM T c z hz hg he)
  have q := absorb_played_charge (G^2/(2*μ)*(1 + Real.log (lossBoundary μ s M)))
    M ((∑ t ∈ range T, z t) - M) (by positivity) hM (by rwa [sub_add_cancel])
  apply q.trans
  unfold lossBoundary curvedLogBound
  rw [Real.log_mul (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem curved_log_order (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (G M : ℝ) (hM : 1 ≤ M) :
    curvedLogBound μ s G M ≤
      ((curvedLogBound μ s G 0 / Real.log 2 + G^2/μ) * Real.log (1+M)) := by
  have hk : 0 ≤ curvedLogBound μ s G 0 := by
    unfold curvedLogBound
    have h := Real.log_nonneg (show (1:ℝ) ≤ 1 + 2*s/μ from le_add_of_nonneg_right (by positivity))
    rw [add_zero,Real.log_one]
    positivity
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h : Real.log 2 ≤ Real.log (1+M) := Real.log_le_log (by norm_num) (by linarith)
  have e := mul_le_mul_of_nonneg_left h (div_nonneg hk hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at e
  rw [add_mul]
  apply le_trans _ (add_le_add_left e _)
  simp only [curvedLogBound,add_zero,Real.log_one]
  exact le_of_eq (by ring)

end BanditRL.OnlineSubgradientPolicy
