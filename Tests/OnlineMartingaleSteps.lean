import BanditRLProof.OnlineMartingaleSteps
import Tests.OnlineFairSign
import Tests.OnlineSignedStakes
import Tests.OnlineBettingGain
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace Tests.OnlineMartingaleStepsCanary

open BanditRL.OnlineBetting Tests.OnlineFairSignCanary Tests.OnlineSignedStakesCanary Tests.OnlineBettingGainCanary

theorem square_withdrawals : ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)),
    Supermartingale (fun t ω => netGain toss stake t ω - (t : ℝ)^2) F law := by
  obtain ⟨F,_,hm⟩ := realized_game
  refine ⟨F, discard_gain law F _ hm (fun t _ => (t : ℝ)^2)
    (fun _ => measurable_const) (fun _ => integrable_const _) ?_⟩
  exact fun t => Filter.Eventually.of_forall fun _ => by
    change (t : ℝ)^2 ≤ ((↑(t+1 : ℕ)) : ℝ)^2
    gcongr
    exact Nat.le_succ t

theorem game_step : ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)),
    ∀ t, law[netGain toss stake (t+1) | F t] =ᵐ[law] netGain toss stake t := by
  obtain ⟨F,_,hm⟩ := realized_game
  exact ⟨F, ((definition_3_6 law F _).mp hm).2.2⟩

theorem withdrawal_step : ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)),
    ∀ t, law[fun ω => netGain toss stake (t+1) ω - ((↑(t+1 : ℕ)) : ℝ)^2 | F t] ≤ᵐ[law]
      (fun ω => netGain toss stake t ω - (t : ℝ)^2) := by
  obtain ⟨F,hm⟩ := square_withdrawals
  exact ⟨F, ((definition_3_7 law F _).mp hm).2.2⟩

end Tests.OnlineMartingaleStepsCanary
