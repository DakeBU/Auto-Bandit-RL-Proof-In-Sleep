import BanditRLProof.RL.GapTransfer
import Tests.ExcessWeight

namespace Tests.GapTransferCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExcessWeightCanary

theorem pair_mean_initial (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) :
    (∫ p, tailTransfer M v 0 p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 0) =
      ∫ z, v (0+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (0+1) :=
  transfer_mean M s₀ π v 0

theorem pair_mean_interior (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) :
    (∫ p, tailTransfer M v 2 p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 2) =
      ∫ z, v (2+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (2+1) :=
  transfer_mean M s₀ π v 2

theorem step_initial (M : Model (Fin 1) (Fin 1)) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (s : Fin 1)
    (hs : v 0 s ≤ c 0 (s,π 0 s) + (1 + ((1 : ℕ):ℝ)⁻¹) * tailTransfer M v 0 (s,π 0 s)) :
    excessPower 1 0 * v 0 s ≤
      (excessPower 1 0 * c 0 (s,π 0 s) - ((1 : ℕ):ℝ)⁻¹ * tailTransfer M v 0 (s,π 0 s)) +
      ∫ z, excessPower 1 (0+1) * v (0+1) z ∂M.P 0 (s,π 0 s) :=
  transfer_step M π 1 v c 0 (by decide) s hs

theorem step_interior (M : Model (Fin 3) (Fin 2)) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (s : Fin 3)
    (hs : v 2 s ≤ c 2 (s,π 2 s) + (1 + ((4 : ℕ):ℝ)⁻¹) * tailTransfer M v 2 (s,π 2 s)) :
    excessPower 4 2 * v 2 s ≤
      (excessPower 4 2 * c 2 (s,π 2 s) - ((4 : ℕ):ℝ)⁻¹ * tailTransfer M v 2 (s,π 2 s)) +
      ∫ z, excessPower 4 (2+1) * v (2+1) z ∂M.P 2 (s,π 2 s) :=
  transfer_step M π 4 v c 2 (by decide) s hs

theorem transferred_initial (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (ht : ∀ s, v 1 s = 0)
    (hs : ∀ j < 1, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((1 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    ((1 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 1, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      ∑ j ∈ range 1, excessPower 1 j * ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  gap_transfers M s₀ π 1 (by decide) v c ht hs

theorem transferred_interior (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (ht : ∀ s, v 4 s = 0)
    (hs : ∀ j < 4, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((4 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    ((4 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 4, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      ∑ j ∈ range 4, excessPower 4 j * ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  gap_transfers M s₀ π 4 (by decide) v c ht hs

theorem future_initial (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (hc : ∀ j < 1, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v 1 s = 0)
    (hs : ∀ j < 1, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((1 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    ((1 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 1, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      (Real.exp 1 - 1) * ∑ j ∈ range 1, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  future_average M s₀ π 1 (by decide) v c hc ht hs

theorem future_interior (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (hc : ∀ j < 4, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v 4 s = 0)
    (hs : ∀ j < 4, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((4 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    ((4 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 4, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      (Real.exp 1 - 1) * ∑ j ∈ range 4, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  future_average M s₀ π 4 (by decide) v c hc ht hs

end Tests.GapTransferCanary
