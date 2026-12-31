import BanditRLProof.OnlineScaledTuning
import Tests.OnlineScaledPrior
import Tests.OnlineScaledVertex

namespace Tests.OnlineScaledTuningCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy
open Tests.OnlineScaledPriorCanary
open Tests.OnlineScaledVertexCanary

local notation "Scale" => (![1,3] : Fin 2 → ℝ)
local notation "Charge" => (![1,-3] : Fin 2 → ℝ)

theorem empty_rate (a : ℝ) : scaleRate 0 a = 1/5 := by
  simp [scaleRate]

theorem unit_rate : scaleRate 1 1 = 1/6 := by
  norm_num [scaleRate]

theorem positive_rate (T : ℕ) : 0 < scaleRate T 1 :=
  (scale_rate T (by norm_num)).1

theorem unit_bound (T : ℕ) :
    1 / scaleRate T 1 + scaleRate T 1 * T ≤ 2 * Real.sqrt (T : ℝ) + 5 := by
  simpa using scale_tradeoff T (show (0:ℝ) < 1 by norm_num)

theorem single_expert :
    scaleSeed (fun _ : Fin 1 => 7) 0 0 = 1 := by
  norm_num [scaleSeed]

theorem negative_run (T : ℕ) :
    ∃ x, x 0 = scaleSeed Scale 0 ∧
      scalePlay (scaleRate T (1 + Real.log 4)) Scale (fun _ => Charge) x T := by
  simpa [Fin.sum_univ_two,show (1 : ℝ) + 3 = 4 by norm_num] using
    scale_tuned_exists 0 pair_positive first_min T (fun _ => Charge) (fun _ _ => within_price)

theorem negative_regret_bound (T : ℕ) :
    ∃ x, x 0 = scaleSeed Scale 0 ∧
      scalePlay (scaleRate T (1 + Real.log 4)) Scale (fun _ => Charge) x T ∧
      (∑ t ∈ range T, ((∑ i, Charge i * x t i) - Charge 1)) ≤
        2 * Scale 1 * Real.sqrt ((T : ℝ) * (1 + Real.log 4)) +
        5 * Scale 1 * (1 + Real.log 4) := by
  obtain ⟨x,hx,h⟩ := scale_tuned_exists 0 pair_positive first_min T
    (fun _ => Charge) (fun _ _ => within_price)
  have hr := scale_tuned_regret 0 first_min hx h 1
  exact ⟨x,hx,by simpa [Fin.sum_univ_two,show (1 : ℝ) + 3 = 4 by norm_num] using h,by simpa [Fin.sum_univ_two,show (1 : ℝ) + 3 = 4 by norm_num] using hr⟩

end Tests.OnlineScaledTuningCanary
