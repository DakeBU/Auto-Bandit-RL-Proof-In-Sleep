import BanditRLProof.RL.ScalarRootIndex
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarRootIndexCanary

open BanditRLProof.RL.FixedPrior

theorem zero_index : rootIndex 0 = 0 := by
  simp [rootIndex]

theorem round_three : rootIndex 3 = 1 := by
  apply Nat.floor_eq_iff (Real.sqrt_nonneg _)|>.mpr
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem last_before_seventeen : rootIndex 288 = 16 := by
  apply Nat.floor_eq_iff (Real.sqrt_nonneg _)|>.mpr
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem at_seventeen : rootIndex 289 = 17 := by
  norm_num [rootIndex,show Real.sqrt 289 = 17 by norm_num]

theorem positive_gap (n : ℕ) (hn : 0 < n) :
    1 ≤ rootIndex n ∧ Real.sqrt n ≤ 2*(rootIndex n:ℝ) := by
  obtain ⟨hk,_,hc⟩ := root_span n hn
  exact ⟨hk,Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩⟩

theorem tail_sixteen : ∀ᶠ n : ℕ in atTop, 16 ≤ rootIndex n :=
  root_diverges.eventually (eventually_ge_atTop 16)

theorem zero_signal_estimate (a : ℝ) (n : ℕ) (hn : 0 < n) :
    2*(1/4*(rootIndex n:ℝ)+1) ≤ (rootIndex n:ℝ)*scaledEnvelope a 1 (rootIndex n) 0 := by
  simpa using rescaled_path a 1 0 (by norm_num) n hn

end Tests.ScalarRootIndexCanary
