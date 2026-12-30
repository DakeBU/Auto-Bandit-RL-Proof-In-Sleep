import BanditRLProof.RL.EpisodeLog
import Tests.EmpiricalPolicy

namespace Tests.EpisodeLogCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EmpiricalPolicyCanary

theorem first_read_query (s₀ : Fin 1) (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (π : ℕ → Fin 1 → Fin 1) :
    let y := recordPath s₀ ω x a (0 : Fin 1).val π
    let p := (y (0 : Fin 1).val,π (0 : Fin 1).val (y (0 : Fin 1).val))
    y ((0 : Fin 1).val+1) = ω ((0 : Fin 1),p,⟨stageVisits x a (0 : Fin 1).val (0 : Fin 1).val p,lt_of_le_of_lt
      (stage_visits_le x a (0 : Fin 1).val (0 : Fin 1).val p) (0 : Fin 1).isLt⟩) := by
  exact record_path_step s₀ ω x a π 0 0

theorem later_read_query (s₀ : Fin 2) (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) (π : ℕ → Fin 2 → Fin 2) :
    let y := recordPath s₀ ω x a (2 : Fin 3).val π
    let p := (y (1 : Fin 2).val,π (1 : Fin 2).val (y (1 : Fin 2).val))
    y ((1 : Fin 2).val+1) = ω ((1 : Fin 2),p,⟨stageVisits x a (1 : Fin 2).val (2 : Fin 3).val p,lt_of_le_of_lt
      (stage_visits_le x a (1 : Fin 2).val (2 : Fin 3).val p) (2 : Fin 3).isLt⟩) := by
  exact record_path_step s₀ ω x a π 2 1

theorem first_retain_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 2) → Fin 1)) :
    let later := recordEpisodes s₀ D ω 2
    let early := recordEpisodes s₀ D ω 1
    later.1 0 = early.1 0 ∧ later.2 0 = early.2 0 := by
  exact earlier_log s₀ D ω 2 0 1 (by decide) (by decide)

theorem later_retain_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2)) :
    let later := recordEpisodes s₀ D ω 3
    let early := recordEpisodes s₀ D ω 2
    later.1 1 = early.1 1 ∧ later.2 1 = early.2 1 := by
  exact earlier_log s₀ D ω 3 1 2 (by decide) (by decide)

theorem first_write_query (s₀ : Fin 1)
    (D : (ℕ → ℕ → Fin 1) → (ℕ → ℕ → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) :
    let r := recordEpisodes s₀ D ω 1
    let old := recordEpisodes s₀ D ω 0
    let π := D old.1 old.2 0
    let y := recordPath s₀ ω old.1 old.2 0 π
    r.1 0 = y ∧ r.2 0 = (fun h => π h (y h)) := by
  exact written_episode s₀ D ω 0 (by decide)

theorem later_write_query (s₀ : Fin 2)
    (D : (ℕ → ℕ → Fin 2) → (ℕ → ℕ → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2)) :
    let r := recordEpisodes s₀ D ω 3
    let old := recordEpisodes s₀ D ω 2
    let π := D old.1 old.2 2
    let y := recordPath s₀ ω old.1 old.2 2 π
    r.1 2 = y ∧ r.2 2 = (fun h => π h (y h)) := by
  exact written_episode s₀ D ω 2 (by decide)

end Tests.EpisodeLogCanary
