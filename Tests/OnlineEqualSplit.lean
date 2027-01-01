import BanditRLProof.OnlineEqualSplit
import Tests.OnlineTrainingEvent
import Tests.OnlineSplitEvents
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineEqualSplitCanary

open BanditRL.OnlineRisk Tests.OnlineTrainingEventCanary Tests.OnlineSplitEventsCanary

theorem sharp_one (δ : ℝ) :
    2 * Real.sqrt (2 * Real.log (2/δ) / 1) +
      2 * Real.sqrt (2 * Real.log (2/δ) / 1) =
      8 * Real.sqrt (Real.log (2/δ) / 2) := by
  rw [show 2 * Real.log (2/δ) / 1 = 4 * (Real.log (2/δ) / 2) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

theorem radii_quarter :
    2 * Real.sqrt (2 * Real.log 8 / 2) + 2 * Real.sqrt (2 * Real.log 16 / 2) ≤
      8 * Real.sqrt (Real.log 16 / 4) := by
  have h := half_sample_radii 2 (1/4) (by norm_num)
  norm_num at h ⊢
  exact h

theorem four_samples (a : ℕ → ℝ) (y F R : ℝ)
    (h : (a 0 + a 1)/2 ≤ F + R/2 + 2 * Real.sqrt (2 * Real.log 8 / 2))
    (w : ∀ i : Fin 2, y ≤ a i.val + 2 * Real.sqrt (2 * Real.log 16 / 2)) :
    y ≤ F + R/2 + 8 * Real.sqrt (Real.log 16 / 4) := by
  have k := equal_split_bound 2 (1/4) (by norm_num) a y F R
  norm_num [sum_range_succ] at h w k ⊢
  linarith only [k h w.1 w.2]

theorem simultaneous_bits (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    ∃ (v : Bool) (E : Set (PairDraw × PairDraw)), MeasurableSet E ∧
      1 - 2 * δ ≤ (bitsLaw.prod bitsLaw).real E ∧
      ∀ p ∈ E, ∀ i : Fin 2, (∀ j : Fin 2,
        sampleRisk bitLoss p.2 (pastBit i.val p.1) ≤ sampleRisk bitLoss p.2 (pastBit j.val p.1)) →
        population (Measure.dirac true) bitLoss (pastBit i.val p.1) ≤
        population (Measure.dirac true) bitLoss v + 2 * penalty v 2 / (2*(2:ℕ)) +
          8 * Real.sqrt (Real.log (2*(2:ℕ)/δ) / (2*(2:ℕ))) := by
  obtain ⟨v,_,h⟩ := split_all_winners bitsLaw (Measure.dirac true) bitLoss bit_joint bit_bounds
    2 bitObs obs_meas obs_indep obs_law pastBit past_rule penalty bit_regret δ hd hl penalty_min
  exact ⟨v,h⟩

end Tests.OnlineEqualSplitCanary
