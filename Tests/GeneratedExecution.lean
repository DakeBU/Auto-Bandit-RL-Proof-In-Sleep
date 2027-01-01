import BanditRLProof.RL.GeneratedExecution
import Tests.EmpiricalPolicy
import Tests.EpisodeLog

namespace Tests.GeneratedExecutionCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EmpiricalPolicyCanary
open Tests.EpisodeLogCanary

theorem first_history_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) :
    let r := recordEpisodes s₀ D ω 1
    let old := recordEpisodes s₀ D ω 0
    pastAgrees 1 0 old.1 old.2 r.1 r.2 := by
  exact earlier_record s₀ D ω 0 (by decide)

theorem later_history_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2)) :
    let r := recordEpisodes s₀ D ω 3
    let old := recordEpisodes s₀ D ω 2
    pastAgrees 2 2 old.1 old.2 r.1 r.2 := by
  exact earlier_record s₀ D ω 2 (by decide)

theorem first_decision_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1))
    (hc : ∀ k < 1, ∀ x a y b, pastAgrees 1 k x a y b → ∀ h < 1, D x a k h = D y b k h) :
    let r := recordEpisodes s₀ D ω 1
    r.1 0 0 = s₀ ∧ r.2 0 0 = D r.1 r.2 0 0 (r.1 0 0) := by
  exact generated_pair s₀ D ω hc 0 (by decide) 0 (by decide)

theorem later_decision_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2))
    (hc : ∀ k < 3, ∀ x a y b, pastAgrees 2 k x a y b → ∀ h < 2, D x a k h = D y b k h) :
    let r := recordEpisodes s₀ D ω 3
    r.1 2 0 = s₀ ∧ r.2 2 1 = D r.1 r.2 2 1 (r.1 2 1) := by
  exact generated_pair s₀ D ω hc 2 (by decide) 1 (by decide)

theorem first_index_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) :
    let r := recordEpisodes s₀ D ω 1
    r.1 (0 : Fin 1).val ((0 : Fin 1).val+1) = ω (rowAddress r.1 r.2 (0 : Fin 1) (0 : Fin 1)) := by
  exact generated_read s₀ D ω 0 0

theorem later_index_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2)) :
    let r := recordEpisodes s₀ D ω 3
    r.1 (2 : Fin 3).val ((1 : Fin 2).val+1) = ω (rowAddress r.1 r.2 (2 : Fin 3) (1 : Fin 2)) := by
  exact generated_read s₀ D ω 2 1

theorem first_trace_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hc : ∀ k < 1, ∀ x a y b, pastAgrees 1 k x a y b → ∀ h < 1, D x a k h = D y b k h) :
    let r := fun ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) => recordEpisodes s₀ D ω 1
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) := by
  exact generated_table (H:=1) (K:=1) s₀ D hc

theorem later_trace_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (hc : ∀ k < 3, ∀ x a y b, pastAgrees 2 k x a y b → ∀ h < 2, D x a k h = D y b k h) :
    let r := fun ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) => recordEpisodes s₀ D ω 3
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) := by
  exact generated_table (H:=2) (K:=3) s₀ D hc

end Tests.GeneratedExecutionCanary
