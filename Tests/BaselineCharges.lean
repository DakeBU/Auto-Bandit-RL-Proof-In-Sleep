import BanditRLProof.RL.BaselineCharges
import Tests.OnlineFairSign
import Tests.BinaryPolicyScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace Tests.BaselineChargesCanary

open BanditRLProof.PolicyGradient Tests.BinaryPolicyScoreCanary Tests.OnlineFairSignCanary

theorem fair_filtration :
    ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)),
      (∀ i, F i = MeasurableSpace.comap (past toss i) inferInstance) ∧
      (∀ i, Indep (MeasurableSpace.comap (toss i) inferInstance) (F i) law) := by
  obtain ⟨F, hp⟩ := past_filtration toss measurable_toss
  exact ⟨F, hp, fun i => by rw [hp i]; exact full_past i⟩

theorem first_sign (ω : ℕ → Bool) : charge toss 0 ω = signedOutcome (ω 0) := by
  rw [net_charge]
  simp [netStep, stakeBefore, toss]

theorem always_false (n : ℕ) :
    (∑ t ∈ range n, charge toss t (fun _ => false)) = 1 - (2:ℝ)^n := by
  rw [prefix_charge]
  simp [toss]

theorem delayed_win :
    (∑ t ∈ range 4, charge toss t (fun i => decide (i = 3))) = 1 := by
  rw [prefix_charge]
  have h : ¬ ∀ j < 4, toss j (fun i => decide (i = 3)) = false := by
    intro hh
    simpa [toss] using hh 3 (by decide)
  rw [if_neg h, sub_zero]

theorem prefix_mean (n : ℕ) :
    (∫ ω, ∑ t ∈ range n, charge toss t ω ∂law) = 0 := by
  obtain ⟨F,hp,hi⟩ := fair_filtration
  have h := predictable_charge law toss measurable_toss F hp fairness hi
  rw [integral_finset_sum _ (fun t _ => (h t).2.1)]
  exact sum_eq_zero fun t _ => (h t).2.2.2

theorem centered_fixed_charge (t : ℕ) :
    law[charge toss t | MeasurableSpace.comap (past toss t) inferInstance] =ᵐ[law]
      (fun _ => 0) := by
  obtain ⟨F,hp,hi⟩ := fair_filtration
  rw [← hp t]
  exact (predictable_charge law toss measurable_toss F hp fairness hi t).2.2.1

end Tests.BaselineChargesCanary
