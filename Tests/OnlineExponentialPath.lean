import BanditRLProof.OnlineExponentialPath
import Tests.OnlineFixedExponential

namespace Tests.OnlineExponentialPathCanary

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit BanditRL.OnlineEntropy.KLBoundary
open Tests.OnlineFixedExponentialCanary

local notation "Prices" => (fun _ : ℕ => (![0,Real.log 3] : Fin 2 → ℝ))
local notation "Alloc" => (egPredict (fun _ => (1:ℝ)⁻¹) Prices)
local notation "Fees" => (fun (_ : ℕ) (x : Fin 2 → ℝ) => Real.log 3 * x 1)

theorem constant_run (T : ℕ) :
    ∃ g : ℕ → Fin 3 → ℝ, egRun 2 (fun _ _ => 7)
      (egPredict (fun _ => (2:ℝ)⁻¹) g) g T := by
  apply eg_run_exists (by norm_num)
  intro _ _ _ _
  exact ⟨0,fun _ _ => by simp⟩

theorem price_run : egRun 1 Fees Alloc Prices 2 := by
  refine ⟨by norm_num,eg_fixed_initial _ _,fun t _ =>
    ⟨(eg_mass _ _ t).1,?_,eg_fixed_step _ _ t⟩⟩
  intro u _
  simp only [Fin.sum_univ_two]
  norm_num
  linarith

theorem legal_odds (x : ℕ → Fin 2 → ℝ) (h : egRun 1 Fees x Prices 2) :
    x 1 0 = 3/4 ∧ x 1 1 = 1/4 := by
  rw [eg_run_predict h 1 (by decide)]
  exact one_tilt

theorem terminal_mass :
    (∑ j, Alloc 2 j) = 1 ∧ 0 < Alloc 2 0 ∧ 0 < Alloc 2 1 := by
  obtain ⟨hm,hp,_⟩ := eg_run_feasible price_run 2 le_rfl
  exact ⟨hm.2,hp 0,hp 1⟩

theorem no_round (g : ℕ → Fin 1 → ℝ) :
    egRun 1 (fun _ _ => 4) (fun _ _ => 1) g 0 :=
  ⟨by norm_num,by simp,by simp⟩

theorem empty_denominator (g : ℕ → Fin 1 → ℝ) :
    0 < ∑ i, (1:ℝ) * Real.exp (-1 * g 0 i) :=
  (eg_run_feasible (no_round g) 0 le_rfl).2.2

end Tests.OnlineExponentialPathCanary
