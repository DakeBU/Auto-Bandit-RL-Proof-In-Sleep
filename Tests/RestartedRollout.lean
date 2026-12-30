import BanditRLProof.RL.RestartedRollout
import Tests.WeightedEpisode

namespace Tests.RestartedRolloutCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.WeightedEpisodeCanary

theorem zero_length {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S) (ht : ∀ z, v 0 z = 0) :
    v 0 s ≤ ∑ j ∈ range 0, (2:ℝ)^j * ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s) π j :=
  weighted_episode M s π 0 v c 2 (by norm_num) ht (by intro j hj; omega)

theorem unit_multiplier {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S) (ht : ∀ z, v 3 z = 0)
    (hs : ∀ j < 3, ∀ z, v j z ≤ c j (z,π j z) + ∫ y, v (j+1) y ∂M.P j (z,π j z)) :
    v 0 s ≤ ∑ j ∈ range 3, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s) π j := by
  simpa using weighted_episode M s π 3 v c 1 (by norm_num) ht (by simpa using hs)

theorem end_restart {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S) (H : ℕ) (hp : 0 < H) (ht : ∀ z, v H z = 0) (hc : ∀ i < H, ∀ p, 0 ≤ c i p)
    (hs : ∀ i < H, ∀ z, v i z ≤ c i (z,π i z) +
      (1 + (H:ℝ)⁻¹) * ∫ y, v (i+1) y ∂M.P i (z,π i z)) :
    v H s ≤ 0 := by
  simpa using (weighted_tail M π H H hp le_rfl s v c ht hc hs).1

theorem restart_one {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S) (ht : ∀ z, v 3 z = 0) (hc : ∀ i < 3, ∀ p, 0 ≤ c i p)
    (hs : ∀ i < 3, ∀ z, v i z ≤ c i (z,π i z) +
      (1 + (3:ℝ)⁻¹) * ∫ y, v (i+1) y ∂M.P i (z,π i z)) :
    v 1 s ≤ Real.exp 1 * ∑ j ∈ range 2, ∫ p, c (1+j) p ∂RL.BellmanRank.pairLaw
      (restartModel M 1) (Measure.dirac s) (fun i => π (1+i)) j := by
  have e := weighted_tail M π 3 1 (by decide) (by decide) s v c ht hc hs
  exact e.1.trans e.2

theorem end_gap_unit (M : Model (Fin 1) (Fin 1)) (b : ℕ → Fin 1 × Fin 1 → ℝ)
    (P : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ) (s : Fin 1) :
    optimismGap M 1 b P 1 s = 0 :=
  terminal_gap M 1 b P s

theorem end_gap_later (M : Model (Fin 3) (Fin 2)) (b : ℕ → Fin 3 × Fin 2 → ℝ)
    (P : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ) (s : Fin 3) :
    optimismGap M 5 b P 5 s = 0 :=
  terminal_gap M 5 b P s

end Tests.RestartedRolloutCanary
