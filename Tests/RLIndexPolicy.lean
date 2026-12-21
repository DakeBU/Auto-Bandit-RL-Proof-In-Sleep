import BanditRLProof.RL.RLIndexPolicy
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLIndexPolicyCanary

theorem first_index (T : ℕ) (δ : ℝ) (ω : ArmRewardStream 2) :
    ucbRun (K := 2) (by decide) T δ ω 2 =
      scoreArgmax (by decide) (fun a : Fin 2 => ω 0 a + bookRadius (T*2) δ 1) := by
  rw [maximizing_play _ _ _ _ le_rfl, index_prefix]
  congr 1
  funext a
  simp only [confidenceScore, initial_count _ (initial_play (by decide : 0 < 2) T δ ω)]
  simp [armPrefixEmpiricalMean, armPrefixSum]

theorem first_tie (T : ℕ) (δ : ℝ) :
    ucbRun (K := 2) (by decide) T δ (fun _ _ => 0) 2 = 0 := by
  rw [first_index]
  simp [scoreArgmax, show List.finRange 2 = [0,1] from rfl]

theorem first_winner (T : ℕ) (δ : ℝ) :
    ucbRun (K := 2) (by decide) T δ (fun _ => ![(0:ℝ),1]) 2 = 1 := by
  rw [first_index]
  norm_num [scoreArgmax, show List.finRange 2 = [0,1] from rfl]

end Tests.RLIndexPolicyCanary
