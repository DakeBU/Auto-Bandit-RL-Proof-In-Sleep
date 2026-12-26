import BanditRLProof.OnlineSampleBudget
import Tests.OnlineAgnosticPAC
import Tests.OnlineEmpiricalWinner
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineSampleBudgetCanary

open BanditRL.OnlineRisk Tests.OnlineAgnosticPACCanary Tests.OnlineEmpiricalWinnerCanary

theorem budget_positive (ε δ : ℝ) : 1 ≤ finiteSampleBudget 2 ε δ := le_max_left _ _

theorem on_threshold :
    let n := finiteSampleBudget 2 (1/2) (1/4)
    2 * Real.sqrt (2 * Real.log 16 / n) ≤ 1/2 := by
  have h := (sufficient_budget (n := 2) (by decide) (1/2) (1/4) (by norm_num)
    (by norm_num) (by norm_num) _ le_rfl).2
  norm_num at h ⊢
  exact h

theorem more_samples (n : ℕ) :
    let m := finiteSampleBudget 2 (1/2) (1/4) + n
    2 * Real.sqrt (2 * Real.log 16 / m) ≤ 1/2 := by
  have h := (sufficient_budget (n := 2) (by decide) (1/2) (1/4) (by norm_num)
    (by norm_num) (by norm_num) _ (Nat.le_add_right _ n)).2
  norm_num at h ⊢
  exact h

theorem two_candidates (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ∃ E : Set (Fin 16 → Bool), MeasurableSet E ∧
      1 - 1/4 ≤ (Measure.pi (fun _ : Fin 16 => ρ)).real E ∧
      ∀ z ∈ E, population ρ hitLoss (empiricalWinner hitLoss 16 z) ≤
        univ.inf' univ_nonempty (population ρ hitLoss) + 2 * Real.sqrt (2 * Real.log 16 / 16) := by
  obtain ⟨E,hm,hp,he⟩ := validation_product ρ hitLoss hit_section hit_cap 16 (by decide)
    univ univ_nonempty (1/4) (by norm_num) (by norm_num)
  refine ⟨E,hm,hp, fun z hz => ?_⟩
  have h := he z hz _ (mem_univ _) (fun x _ => empirical_minimum hitLoss 16 z x)
  norm_num at h ⊢
  exact h

end Tests.OnlineSampleBudgetCanary
