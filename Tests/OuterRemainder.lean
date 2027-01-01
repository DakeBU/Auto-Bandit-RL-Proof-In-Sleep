import BanditRLProof.RL.OuterRemainder
import Tests.ObservableWeight
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.OuterRemainderCanary

open BanditRLProof.PolicyGradient Tests.ObservableWeightCanary

theorem sharp_tail :
    ‖(∑' n : ℕ, ((1:ℝ)/2)^n • (1:ℝ)) - ∑ n ∈ range 2, ((1:ℝ)/2)^n • (1:ℝ)‖ =
      ((1:ℝ)/2)^2 * 1 / (1 - 1/2) := by
  simp only [smul_eq_mul, mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [sum_range_succ]

theorem empty_prefix (v : ℕ → ℝ) (hv : ∀ n, ‖v n‖ ≤ 3) :
    ‖∑' n, (0:ℝ)^n • v n‖ ≤ 3 := by
  simpa using (outer_remainder 0 3 le_rfl zero_lt_one (by norm_num) v hv).2 0

theorem zero_discount (v : ℕ → ℝ) (hv : ∀ n, ‖v n‖ ≤ 3) :
    (∑' n, (0:ℝ)^n • v n) = v 0 := by
  simpa [sub_eq_zero] using (outer_remainder 0 3 le_rfl zero_lt_one (by norm_num) v hv).2 1

theorem mean_width (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ‖(∫ b, ∑' n : ℕ, ((1:ℝ)/2)^n • signWeight (b,b) ∂ν) -
      ∫ b, ∑ n ∈ range 3, ((1:ℝ)/2)^n • signWeight (b,b) ∂ν‖ ≤ 1 / 4 := by
  have h := (discounted_mean ν (1/2) 1 (by norm_num) (by norm_num) zero_le_one
    (fun _ b => signWeight (b,b))
    (fun _ => Integrable.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable) 1
      (Eventually.of_forall fun b => weight_cap (b,b))) (fun _ b => weight_cap (b,b))).2.2 3
  convert h using 1
  norm_num

theorem discount_one : ¬Summable (fun n : ℕ => ‖(1:ℝ)^n • (1:ℝ)‖) := by
  intro h
  have ht := h.tendsto_atTop_zero
  simp only [one_pow, one_smul, norm_one] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Tests.OuterRemainderCanary
