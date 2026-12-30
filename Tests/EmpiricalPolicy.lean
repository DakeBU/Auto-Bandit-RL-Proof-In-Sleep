import BanditRLProof.RL.EmpiricalPolicy

namespace Tests.EmpiricalPolicyCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem first_counter_query (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1)
    (y : ℕ → ℕ → Fin 1) (b : ℕ → ℕ → Fin 1)
    (hp : pastAgrees 1 0 x a y b) (p : Fin 1 × Fin 1) :
    stageVisits x a 0 0 p = stageVisits y b 0 0 p ∧
    ∀ z, stageTransitions x a 0 0 p z = stageTransitions y b 0 0 p z := by
  exact counts_agree x a y b 0 0 (by decide) hp p

theorem later_counter_query (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2)
    (y : ℕ → ℕ → Fin 2) (b : ℕ → ℕ → Fin 2)
    (hp : pastAgrees 2 2 x a y b) (p : Fin 2 × Fin 2) :
    stageVisits x a 1 2 p = stageVisits y b 1 2 p ∧
    ∀ z, stageTransitions x a 1 2 p z = stageTransitions y b 1 2 p z := by
  exact counts_agree x a y b 1 2 (by decide) hp p

theorem first_estimate_query (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1)
    (y : ℕ → ℕ → Fin 1) (b : ℕ → ℕ → Fin 1)
    (hp : pastAgrees 1 0 x a y b) (p : Fin 1 × Fin 1) (q : Fin 1 → ℝ) :
    stageModel x a 0 0 p q = stageModel y b 0 0 p q := by
  exact empirical_agrees x a y b 0 0 (by decide) hp p q

theorem later_estimate_query (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2)
    (y : ℕ → ℕ → Fin 2) (b : ℕ → ℕ → Fin 2)
    (hp : pastAgrees 2 2 x a y b) (p : Fin 2 × Fin 2) (q : Fin 2 → ℝ) :
    stageModel x a 1 2 p q = stageModel y b 1 2 p q := by
  exact empirical_agrees x a y b 1 2 (by decide) hp p q

theorem first_policy_query (M : Model (Fin 1) (Fin 1)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (y : ℕ → ℕ → Fin 1) (b : ℕ → ℕ → Fin 1)
    (hp : pastAgrees 1 0 x a y b) :
    empiricalPolicy M 1 1 δ q x a 0 0 = empiricalPolicy M 1 1 δ q y b 0 0 := by
  exact empirical_policy_causal M 1 1 δ q 0 x a y b hp 0 (by decide)

theorem later_policy_query (M : Model (Fin 2) (Fin 2)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ)
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) (y : ℕ → ℕ → Fin 2) (b : ℕ → ℕ → Fin 2)
    (hp : pastAgrees 2 2 x a y b) :
    empiricalPolicy M 2 3 δ q x a 2 1 = empiricalPolicy M 2 3 δ q y b 2 1 := by
  exact empirical_policy_causal M 2 3 δ q 2 x a y b hp 1 (by decide)

theorem first_greedy_query (M : Model (Fin 1) (Fin 1)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ k < 1, ∀ i < 1, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 1, ∀ i < 1, ∀ p, ∑ z, q k i p z = 1) (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) :
    greedyEpisode 1 1 δ M x a 0 (empiricalPolicy M 1 1 δ q x a 0) := by
  exact empirical_policy_greedy M 1 1 δ q hq ht x a 0 (by decide)

theorem later_greedy_query (M : Model (Fin 2) (Fin 2)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ)
    (hq : ∀ k < 3, ∀ i < 2, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 3, ∀ i < 2, ∀ p, ∑ z, q k i p z = 1) (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) :
    greedyEpisode 2 3 δ M x a 2 (empiricalPolicy M 2 3 δ q x a 2) := by
  exact empirical_policy_greedy M 2 3 δ q hq ht x a 2 (by decide)

end Tests.EmpiricalPolicyCanary
