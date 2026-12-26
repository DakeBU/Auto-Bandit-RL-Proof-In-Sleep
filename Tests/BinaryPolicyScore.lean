import BanditRLProof.RL.BinaryPolicyScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace Tests.BinaryPolicyScoreCanary

open BanditRLProof.PolicyGradient

theorem fair_action (b : Bool) : binaryPolicy 0 b = 1/2 :=
  (binary_score.2.2 b).1

theorem sign_scores : rowScore true = 1 ∧ rowScore false = -1 :=
  ⟨(binary_score.2.2 true).2,(binary_score.2.2 false).2⟩

theorem score_norm (a : Bool) : ‖rowScore a‖ = 1 := by
  cases a <;> norm_num [sign_scores.1, sign_scores.2]

theorem no_ordered_limit (a : ℕ → Bool) (r L : ℝ) (hr : r ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ t ∈ range n, r * rowScore (a t)) atTop (𝓝 L) := by
  intro h
  have hd := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  simp only [Function.comp_apply, sum_range_succ, add_sub_cancel_left,
    norm_mul, score_norm, mul_one, sub_self, norm_zero] at hd
  exact (norm_ne_zero_iff.mpr hr) (tendsto_nhds_unique tendsto_const_nhds hd)

theorem no_raw_limit (a : ℕ → Bool) (L : ℝ) :
    ¬ Tendsto (fun n : ℕ => ∑ t ∈ range n, rowScore (a t)) atTop (𝓝 L) := by
  simpa only [one_mul] using no_ordered_limit a 1 L one_ne_zero

theorem no_return_limit (a : ℕ → Bool) (L : ℝ) :
    ¬ Tendsto (fun n : ℕ => ∑ t ∈ range n, (2:ℝ) * rowScore (a t)) atTop (𝓝 L) :=
  no_ordered_limit a 2 L (by norm_num)

end Tests.BinaryPolicyScoreCanary
