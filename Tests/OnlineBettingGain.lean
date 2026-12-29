import BanditRLProof.OnlineBettingGain
import Tests.OnlineFairSign
import Tests.OnlineSignedStakes
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace Tests.OnlineBettingGainCanary

open BanditRL.OnlineBetting Tests.OnlineFairSignCanary Tests.OnlineSignedStakesCanary

theorem two_rounds (ω : ℕ → Bool) :
    netGain toss stake 2 ω =
      signedOutcome (ω 0) + signedOutcome (ω 0) * signedOutcome (ω 1) := by
  simp [netGain, sum_range_succ, netStep, stake, past, toss]

theorem lost_both : netGain toss stake 2 (fun i => decide (i = 1)) = -2 := by
  rw [two_rounds]
  norm_num [signedOutcome]

theorem recovered : netGain toss stake 2 (fun _ => false) = 0 := by
  rw [two_rounds]
  norm_num [signedOutcome]

theorem realized_game : ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)),
    (∀ t, F t = MeasurableSpace.comap (past toss t) inferInstance) ∧
    Martingale (netGain toss stake) F law := by
  obtain ⟨F,hF⟩ := past_filtration toss measurable_toss
  have h (i : ℕ) : Indep (MeasurableSpace.comap (toss i) inferInstance) (F i) law := by
    rw [hF]
    exact full_past i
  exact ⟨F,hF,(example_3_8 law toss measurable_toss F hF fairness h stake).2.1⟩

theorem dependence_breaks_gain :
    ¬ ∃ F : Filtration ℕ (inferInstance : MeasurableSpace Bool),
       Martingale (netGain (fun (_ : ℕ) b => b) stake) F fair := by
  rintro ⟨F, h⟩
  let g := netGain (fun (_ : ℕ) (b : Bool) => b) stake
  have same : ∫ b, g 2 b ∂fair = ∫ b, g 1 b ∂fair := by
    rw [← integral_condExp (F.le 1) (f := g 2)]
    exact integral_congr_ae (h.condExp_ae_eq (show 1 ≤ 2 by decide))
  have inc : g 2 = fun b => g 1 b + 1 := by
    funext b
    unfold g netGain
    rw [sum_range_succ, biased_second_step]
  rw [inc, integral_add (show Integrable (g 1) fair from h.integrable 1)
    (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul] at same
  norm_num at same

end Tests.OnlineBettingGainCanary
