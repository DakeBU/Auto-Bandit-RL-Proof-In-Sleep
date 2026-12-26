import BanditRLProof.RL.BaselineSeries
import Tests.OnlineFairSign
import Tests.BinaryPolicyScore
import Tests.BaselineCharges
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace Tests.BaselineSeriesCanary

open BanditRLProof.PolicyGradient Tests.BinaryPolicyScoreCanary Tests.BaselineChargesCanary Tests.OnlineFairSignCanary

theorem product_witness :
    (∀ t, Integrable (charge toss t) law ∧ (∫ ω, charge toss t ω ∂law) = 0) ∧
    (∀ᵐ ω ∂law, HasSum (fun t => charge toss t ω) 1) ∧
    Integrable (fun ω => ∑' t, charge toss t ω) law ∧
    (∫ ω, ∑' t, charge toss t ω ∂law) = 1 ∧
    (∫ ω, ∑' t, -charge toss t ω ∂law) = -1 ∧
    ¬ Summable (fun t => ∫ ω, ‖charge toss t ω‖ ∂law) := by
  obtain ⟨F,hp,hi⟩ := fair_filtration
  have h := baseline_witness law toss measurable_toss F hp fairness hi
  exact ⟨fun t => (h.1 t).2, h.2⟩

theorem first_success_probability (n : ℕ) :
    law.real {ω | ∀ i < n, ω i = false} = ((1:ℝ)/2)^n := by
  obtain ⟨F,hp,hi⟩ := fair_filtration
  exact no_action_probability law toss measurable_toss F hp fairness hi n

theorem expected_absolute (t : ℕ) :
    (∫ ω, ‖charge toss t ω‖ ∂law) = 1 := by
  let E := {ω : ℕ → Bool | ∀ i < t, ω i = false}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i, ⋂ (_ : i < t), toss i ⁻¹' {false} := by
      ext ω
      simp [E, toss]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_toss i (measurableSet_singleton _)
  have he (ω : ℕ → Bool) :
      ‖charge toss t ω‖ = (2:ℝ)^t * E.indicator 1 ω := by
    have hx : (∀ j, past toss t ω j = false) ↔ ω ∈ E :=
      ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.val i.isLt⟩
    rw [charge, norm_mul, score_norm, mul_one, stakeBefore]
    by_cases ha : ω ∈ E
    · rw [if_pos (hx.mpr ha), ← mul_pow, Set.indicator_of_mem ha]
      norm_num [norm_pow]
    · rw [if_neg (mt hx.mp ha), Set.indicator_of_notMem ha]
      simp
  simp_rw [he]
  rw [integral_const_mul, integral_indicator_one hE]
  change (2:ℝ)^t * law.real {ω | ∀ i < t, ω i = false} = 1
  rw [first_success_probability, ← mul_pow]
  norm_num

theorem mean_does_not_commute :
    (∑' t, ∫ ω, charge toss t ω ∂law) ≠ (∫ ω, ∑' t, charge toss t ω ∂law) := by
  have h (i : ℕ) := (product_witness.1 i).2
  simp_rw [h]
  rw [tsum_zero, product_witness.2.2.2.1]
  exact zero_ne_one

theorem zero_reward_gradient : HasDerivAt
    (fun _ : ℝ => ∑' t : ℕ, ((1:ℝ)/2)^t * 0) 0 0 :=
  hasDerivAt_const _ _

theorem zero_reward_estimator :
    Integrable (fun ω => ∑' t, ((1:ℝ)/2)^t *
      (0 - stakeBefore t (past toss t ω)) * rowScore (toss t ω)) law ∧
    (∫ ω, ∑' t, ((1:ℝ)/2)^t * (0 - stakeBefore t (past toss t ω)) *
      rowScore (toss t ω) ∂law) = -1 := by
  have he : (fun ω => ∑' t, ((1:ℝ)/2)^t * (0 - stakeBefore t (past toss t ω)) *
      rowScore (toss t ω)) = fun ω => ∑' t, -charge toss t ω := by
    simp only [charge, zero_sub, mul_neg, neg_mul]
  rw [he]
  refine ⟨?_, product_witness.2.2.2.2.1⟩
  simp_rw [tsum_neg]
  exact product_witness.2.2.1.neg

end Tests.BaselineSeriesCanary
