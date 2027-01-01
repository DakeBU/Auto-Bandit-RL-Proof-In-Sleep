import BanditRLProof.RL.BoundedBaseline
import Tests.OnlineSignedStakes
import Tests.BaselineExchange
import Tests.BaselineAdjustment
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Tests.BoundedBaselineCanary

open BanditRLProof.PolicyGradient Tests.BaselineExchangeCanary Tests.BaselineAdjustmentCanary Tests.OnlineFairSignCanary Tests.OnlineSignedStakesCanary BanditRL.OnlineBetting

theorem offset_bounds (t : ℕ) : ∀ᵐ ω ∂law,
    |offset t ω| ≤ 2 ∧ ‖bitScore t ω‖ ≤ 1 := by
  filter_upwards with ω
  rw [bit_score_norm, offset]
  split <;> norm_num

theorem offset_absolute :
    Summable (fun t => ∫ ω, ‖((1:ℝ)/2)^t • (offset t ω • bitScore t ω)‖ ∂law) := by
  obtain ⟨F,_,hi,_⟩ := bit_history
  exact (bounded_charges law F (1/2) (by norm_num) (by norm_num) offset bitScore
    (offset_known F) hi 2 1 (by norm_num) (by norm_num) offset_bounds).2

theorem offset_preserves :
    Integrable (fun ω => ∑' t, adjust t ω) law ∧
    (∫ ω, ∑' t, adjust t ω ∂law) = 1 := by
  obtain ⟨F,_,hi,hz⟩ := bit_history
  have h := bounded_baseline law F (1/2) (by norm_num) (by norm_num) offset bitScore
    (offset_known F) hi hz 2 1 (by norm_num) (by norm_num) offset_bounds valueAt
    (fun _ => 1) 1 (integrable_const _) (Eventually.of_forall raw_exact) (by simp)
  exact h.2.2

theorem adjusted_variance :
    (∫ ω, ((∑' t, adjust t ω) - 1)^2 ∂law) = 4 := by
  simp_rw [squared_change]
  simp

theorem original_variance :
    (∫ ω, ((∑' t, ((1:ℝ)/2)^t • (valueAt t ω • bitScore t ω)) - 1)^2 ∂law) = 0 := by
  have h (ω : Tape) := (raw_exact ω).tsum_eq
  simp_rw [h]
  simp

theorem fixed_baseline :
    (∫ ω, ∑' t, ((1:ℝ)/2)^t • ((2:ℝ) • bitScore t ω) ∂law) = 0 := by
  obtain ⟨F,_,hi,hz⟩ := bit_history
  have h := bounded_charges law F (1/2) (by norm_num) (by norm_num) (fun _ _ => 2)
    bitScore (fun _ => stronglyMeasurable_const) hi 2 1 (by norm_num) (by norm_num)
    (fun t => Eventually.of_forall fun ω => by rw [bit_score_norm]; norm_num)
  exact (baseline_zero law F (1/2) (fun _ _ => 2) bitScore
    (fun _ => stronglyMeasurable_const) hi hz h.1 h.2).2.2

end Tests.BoundedBaselineCanary
