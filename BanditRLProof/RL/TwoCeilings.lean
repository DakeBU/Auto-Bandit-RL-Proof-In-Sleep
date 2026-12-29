import BanditRLProof.RL.ZeroStageModel
import BanditRLProof.RL.ExactUniformRate
import BanditRLProof.RL.RankRounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 100. With multiplier eight and a fixed
confidence threshold, the two possible counts are fourteen and ten.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem explicit_counts :
    rankRounds 1 1 1 1 1 = 14 ∧ rankRounds 1 1 1 1 2 = 10 := by
  have h1 : rankLog 1 1 1 1 1 = 1 + Real.log 2 := by
    norm_num [rankLog,rankRatio]
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp]
  have h2 : rankLog 1 1 1 1 2 = 1 + Real.log (5/4) := by
    unfold rankLog rankRatio
    rw [show (1:ℝ)^2*1^2/2^2+1 = 5/4 by norm_num]
    simp only [Nat.cast_one,mul_one]
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp]
  have hlo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/4)⁻¹)
  rw [Real.log_inv] at hlo
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  constructor
  · unfold rankRounds
    rw [h1,Nat.ceil_eq_iff (by decide)]
    norm_num
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  · unfold rankRounds
    rw [h2,Nat.ceil_eq_iff (by decide)]
    norm_num
    constructor <;> linarith only [hlo,hhi]

theorem two_ceilings :
  let rate := fun (_ : ℕ) (p : ℝ) => if 1/24 < p then (1:ℝ) else 2
  let q := fun (_ : Unit) (_ : ℕ) (_ : Unit × Unit) => (0:ℝ)
  let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
  uniformRate 1 (scoreFamily zeroStage 1 q) rate ∧
    uniformRate 1 (weightedFamily zeroStage 1 q π) rate ∧
    (∀ T : ℕ, 0 < T →
      rankRounds 1 1 1 1 (rate 1 ((1/2)/T)) = if T < 12 then 14 else 10) ∧
    ¬ ∃ T : ℕ, 0 < T ∧ T = rankRounds 1 1 1 1 (rate 1 ((1/2)/T)) := by
  let rate := fun (_ : ℕ) (p : ℝ) => if 1/24 < p then (1:ℝ) else 2
  have hp (m : ℕ) (_ : m > 0) (p : ℝ) (_ : 0 < p) (_ : p < 1) : 0 ≤ rate m p := by
    unfold rate
    split <;> norm_num
  have hl := zero_stage_model.2.2.2.1
  have h (t : ℕ) (ht : 0 < t) :
      rankRounds 1 1 1 1 (rate 1 ((1/2)/t)) = if t < 12 then 14 else 10 := by
    have hi : (1:ℝ)/24 < (1/2)/t ↔ t < 12 := by
      rw [lt_div_iff₀ (by positivity : (0:ℝ) < t)]
      have he : (1:ℝ)/24*t < 1/2 ↔ (t:ℝ) < 12 := by constructor <;> intro <;> linarith
      exact he.trans (by norm_cast)
    unfold rate
    by_cases hx : t < 12
    · rw [if_pos (hi.mpr hx),if_pos hx]
      exact explicit_counts.1
    · rw [if_neg (mt hi.mp hx),if_neg hx]
      exact explicit_counts.2
  refine ⟨exact_uniform_rate _ _ _ (fun i hi g z => (hl i hi g z).1) hp,
    exact_uniform_rate _ _ _ (fun i hi g z => (hl i hi g z).2) hp,h,?_⟩
  rintro ⟨t,ht,he⟩
  have h' := he.trans (h t ht)
  split at h' <;> omega

end BanditRLProof.RL.BellmanRank
