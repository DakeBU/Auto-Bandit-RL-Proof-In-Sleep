import BanditRLProof.OnlineCoinLower
import Tests.OnlineScaledCoin
import Tests.OnlineFairBank
import Tests.OnlineFractionStakes
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace Tests.OnlineCoinLowerCanary

open BanditRL.OnlineLower Tests.OnlineScaledCoinCanary Tests.OnlineFairBankCanary Tests.OnlineFractionStakesCanary

theorem extremal_signed_path (B : Bettor)
    (safe : ∀ c : ℕ → ℝ, (∀ t < 2, c t = -3 ∨ c t = 3) → 0 ≤ betBank B 1 c 2) :
    ∃ c : ℕ → ℝ, (∀ t < 2, c t = -3 ∨ c t = 3) ∧ 6 ≤ |ktPrefix c 2| ∧
      betBank B 1 c 2 ≤ 3/2 * (2/Real.sqrt 2+1) * Real.exp (2*Real.log 2) := by
  obtain ⟨c,hc,hv,hw,_⟩ := theorem_5_5 2 1 (by decide) (by decide) zero_lt_one le_rfl 3 1
    (by norm_num) (by norm_num) B safe
  refine ⟨c,hc,?_,?_⟩
  · norm_num at hv
    exact hv
  · norm_num [bernoulliKLCore] at hw ⊢
    exact hw

theorem half_bank_tape :
    ∃ c : ℕ → ℝ, (∀ t < 2, c t = -2 ∨ c t = 2) ∧ 4 ≤ |ktPrefix c 2| ∧
      (∏ t ∈ range 2, (1 + c t * (1/2:ℝ))) ≤ 3/2 * (2/Real.sqrt 2+1) * Real.exp (111/80) := by
  obtain ⟨c,hc,hv,hw,hu⟩ := fraction_path_bound 2 1 (by decide) (by decide) zero_lt_one le_rfl 2 1
    (by norm_num) (by norm_num) halfBank (by intros; norm_num [halfBank])
  refine ⟨c,hc,?_,?_⟩
  · norm_num at hv
    exact hv
  · have hc' := hw.trans hu
    norm_num [halfBank] at hc' ⊢
    exact hc'

end Tests.OnlineCoinLowerCanary
