import BanditRLProof.RL.RLPrefixConfidence
import BanditRLProof.Algorithms.ETCRealEmpiricalMean
import Mathlib.Analysis.Complex.ExponentialBounds
/-!
Agarwal et al., June 27, 2026, Section 5.1.1, p. 64. Exact cost on success and two distinct boundary checks.
The tie concerns a numerical implication. The ceiling example uses deterministic rewards.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Real threshold before choosing an integer number of pulls. -/
def sampleThreshold (K : ℕ) (δ d : ℝ) :=
  8 * Real.log (2 * (K:ℝ) / δ) / d^2

theorem optimal_gap {K : ℕ} (μ : Fin K → ℝ) (b : Fin K) (h : ∀ a, μ a ≤ μ b) :
    realMeanGap μ b = 0 := by
  letI : Nonempty (Fin K) := ⟨b⟩
  exact sub_eq_zero.mpr (le_antisymm (ciSup_le h) (le_ciSup (f := μ) (by simp) b))

theorem exact_cost :
  ∀ {K m T : ℕ} (μ : Fin K → ℝ) (b : Fin K) (x : ActionTrace (Fin K)),
    (∀ a, μ a ≤ μ b) → m*K ≤ T → (∀ a, pullCount x a (m*K) = m) →
    (∀ t, m*K ≤ t → t < T → x t = b) →
    realMeanRegret μ x T = (m:ℝ) * ∑ a, realMeanGap μ a := by
  intro K m T μ b x h ht he hc
  have hsame : realMeanRegret μ x (m*K) = realMeanRegret μ x T := by
    rw [realMeanRegret_eq_finset_sum_gap, realMeanRegret_eq_finset_sum_gap]
    refine sum_subset (range_mono ht) ?_
    intro t ht' hnot
    rw [hc t (le_of_not_gt (mt mem_range.mpr hnot)) (mem_range.mp ht'), optimal_gap μ b h]
  rw [← hsame, realMeanRegret_eq_sum_gap_mul_pullCount, mul_sum]
  exact sum_congr rfl fun a _ => by rw [he a, mul_comm]

theorem rounded_cost {K : ℕ} (μ : Fin K → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hg : 0 < ∑ a, realMeanGap μ a) :
    z * (∑ a, realMeanGap μ a) ≤ (⌈z⌉₊ : ℝ) * (∑ a, realMeanGap μ a) ∧
    (⌈z⌉₊ : ℝ) * (∑ a, realMeanGap μ a) < (z+1) * (∑ a, realMeanGap μ a) :=
  ⟨mul_le_mul_of_nonneg_right (Nat.le_ceil z) hg.le,
   mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hz) hg⟩

theorem two_gaps :
    realMeanGap ![(0:ℝ), 1] 0 = 1 ∧ realMeanGap ![(0:ℝ), 1] 1 = 0 := by
  have h := optimal_gap ![(0:ℝ), 1] 1 (by intro a; fin_cases a <;> norm_num)
  refine ⟨?_, h⟩
  unfold realMeanGap at *
  norm_num at *
  linarith

theorem tie_selection :
  let μ : Fin 2 → ℝ := ![0, 1]
  let s : Fin 2 → ℝ := fun _ => 1/2
  (∀ a, |s a - μ a| ≤ realMeanGap μ 0 / 2) ∧ s 0 = s 1 ∧
    μ (ETC.realArgmaxCommit (by decide) s) < μ 1 := by
  change (∀ a : Fin 2, |1/2 - ![(0:ℝ), 1] a| ≤ realMeanGap ![(0:ℝ), 1] 0 / 2) ∧
    (1/2:ℝ) = 1/2 ∧ ![(0:ℝ), 1] (ETC.realArgmaxCommit (K := 2) (by decide)
      (fun _ => 1/2)) < 1
  refine ⟨?_, rfl, ?_⟩
  · rw [two_gaps.1]
    intro a
    fin_cases a <;> norm_num
  · simp [ETC.realArgmaxCommit, show List.finRange 2 = [0, 1] from rfl]

theorem threshold_interval :
    16 < sampleThreshold 2 (1/2) 1 ∧ sampleThreshold 2 (1/2) 1 < 17 := by
  have hl : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  norm_num [sampleThreshold, hl]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem ceiling_failure :
  let μ : Fin 2 → ℝ := ![0, 1]
  let z := sampleThreshold 2 (1/2) (realMeanGap μ 0)
  let m := ⌈z⌉₊
  let s := fun a => armPrefixEmpiricalMean a m (fun _ => μ)
  let b := ETC.realArgmaxCommit (by decide) s
  let x := ETC.actionWithCommit ⟨by decide, m⟩ b
  m = 17 ∧ m*2 < 35 ∧ b = 1 ∧ realMeanRegret μ x 35 = 17 ∧
    z * (∑ a, realMeanGap μ a) < realMeanRegret μ x 35 := by
  have hceil : ⌈sampleThreshold 2 (1/2) 1⌉₊ = 17 := by
    apply Nat.ceil_eq_iff (by decide : 17 ≠ 0) |>.mpr
    norm_num
    exact ⟨threshold_interval.1, threshold_interval.2.le⟩
  have hs : (fun a => armPrefixEmpiricalMean a 17 (fun _ => ![(0:ℝ), 1])) =
      ![(0:ℝ), 1] := by
    funext a
    simp [armPrefixEmpiricalMean, armPrefixSum]
  have hb : ETC.realArgmaxCommit (by decide) ![(0:ℝ), 1] = 1 := by
    norm_num [ETC.realArgmaxCommit, show List.finRange 2 = [0, 1] from rfl]
  have hc := exact_cost (m := 17) (T := 35) ![(0:ℝ), 1] 1
    (ETC.actionWithCommit ⟨by decide, 17⟩ 1) (by intro a; fin_cases a <;> norm_num)
    (by decide) (ETC.pullCount_actionWithCommit_explorationPulls_mul_K_eq _ _)
    (fun _ ht _ => ETC.actionWithCommit_eq_commitArm_of_ge _ _ ht)
  rw [Fin.sum_univ_two, two_gaps.1, two_gaps.2] at hc
  dsimp only
  rw [two_gaps.1, hceil, hs, hb, hc, Fin.sum_univ_two, two_gaps.1, two_gaps.2]
  norm_num
  exact threshold_interval.2

end BanditRLProof.RL.Exploration
