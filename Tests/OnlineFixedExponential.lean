import BanditRLProof.OnlineFixedExponential

namespace Tests.OnlineFixedExponentialCanary

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit BanditRL.OnlineEntropy.KLBoundary

local notation "OddsCost" => (fun _ : ℕ => (![0,Real.log 3] : Fin 2 → ℝ))
local notation "Odds" => (egPredict (fun _ => (1:ℝ)⁻¹) OddsCost)

theorem uniform_three (g : ℕ → Fin 3 → ℝ) (j : Fin 3) :
    egPredict (fun _ => (2:ℝ)⁻¹) g 0 j = 1/3 := by
  simpa using eg_fixed_initial 2 g j

theorem one_tilt : Odds 1 0 = 3/4 ∧ Odds 1 1 = 1/4 := by
  have h (j : Fin 2) := eg_fixed_step 1 OddsCost 0 j
  rw [h 0,h 1]
  simp only [eg_fixed_initial,Fin.sum_univ_two]
  norm_num [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 3)]

theorem fresh_input (v : Fin 2 → ℝ) :
    egPredict (fun _ => (1:ℝ)⁻¹) (Function.update OddsCost 1 v) 1 0 = 3/4 := by
  rw [eg_fixed_prefix 1 _ OddsCost 1 (by
    intro i hi
    exact Function.update_of_ne hi.ne _ _)]
  exact one_tilt.1

theorem zero_scale (g : ℕ → Fin 2 → ℝ) :
    egPredict (fun _ => (0:ℝ)⁻¹) g 1 0 = 1/2 := by
  rw [eg_fixed_step 0 g 0 0]
  simp only [eg_fixed_initial,Fin.sum_univ_two]
  norm_num

end Tests.OnlineFixedExponentialCanary
