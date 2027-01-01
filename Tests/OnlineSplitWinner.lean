import BanditRLProof.OnlineSplitWinner
import Tests.OnlineTrainingEvent
import Tests.OnlineSplitEvents
import Tests.OnlineEqualSplit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineSplitWinnerCanary

open BanditRL.OnlineRisk Tests.OnlineTrainingEventCanary Tests.OnlineSplitEventsCanary Tests.OnlineEqualSplitCanary

theorem output_is_meas :
    Measurable (heldOutModel bitLoss (fun i : Fin 2 => pastBit i.val) 2) :=
  split_model_measurable bitLoss bit_joint 2 bitObs obs_meas pastBit past_rule

theorem repeated_bit (z : PairDraw) :
    heldOutModel bitLoss (fun i : Fin 2 => pastBit i.val) 2 (fun _ => true,z) = true := by
  unfold heldOutModel pastBit
  simp

theorem bit_risk (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    1 - 2 * δ ≤ (bitsLaw.prod bitsLaw).real {p |
      population (Measure.dirac true) bitLoss (heldOutModel bitLoss (fun i : Fin 2 => pastBit i.val) 2 p) ≤
        1/2 + 8 * Real.sqrt (Real.log (4/δ)/4)} := by
  obtain ⟨v,hv,h⟩ := train_then_validate bitsLaw (Measure.dirac true) bitLoss bit_joint bit_bounds
    2 bitObs obs_meas obs_indep obs_law pastBit past_rule penalty bit_regret δ hd hl penalty_min
  have he : v = true := by
    specialize hv true
    cases v
    · norm_num [population,bitLoss,penalty] at hv
    · rfl
  subst v
  have hz : population (Measure.dirac true) bitLoss true = 0 := by simp [population,bitLoss]
  have hp := h.2
  norm_num [hz, penalty] at hp ⊢
  exact hp

theorem bit_quarter :
    1/2 ≤ (bitsLaw.prod bitsLaw).real {p |
      population (Measure.dirac true) bitLoss (heldOutModel bitLoss (fun i : Fin 2 => pastBit i.val) 2 p) ≤
        1/2 + 8 * Real.sqrt (Real.log 16/4)} := by
  have h := bit_risk (1/4) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Tests.OnlineSplitWinnerCanary
