import BanditRLProof.OnlineSparseLeader
import Tests.OnlineKnownPenalty
import Tests.OnlineShrinkage
import Tests.OnlineThresholdMinimum

namespace Tests.OnlineSparseLeaderCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk BanditRL.OnlineLearning.Leader
open Tests.OnlineKnownPenaltyCanary
open Tests.OnlineShrinkageCanary
open Tests.OnlineThresholdMinimumCanary

theorem separate_empty (g : ℕ → Fin 0 → ℝ) (x : Fin 0 → ℝ) :
    l1Objective 2 1 0 g 0 x =
    ∑ j, absCost (2 * Real.sqrt (((0:ℕ):ℝ)+1) / 1) (0 * (((0:ℕ):ℝ)+1))
      (∑ i ∈ range 0, g i j) (x j) :=
  sparse_separation 2 1 0 g 0 x

theorem separate_history (g : ℕ → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    l1Objective 2 1 2 g 3 x =
    ∑ j, absCost (2 * Real.sqrt (((3:ℕ):ℝ)+1) / 1) (2 * (((3:ℕ):ℝ)+1))
      (∑ i ∈ range 3, g i j) (x j) :=
  sparse_separation 2 1 2 g 3 x

theorem thresholds_empty (g : ℕ → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    (∀ y, l1Objective 2 1 0 g 0 x ≤ l1Objective 2 1 0 g 0 y) ↔
      ∀ j, x j = softThreshold (2 * Real.sqrt (((0:ℕ):ℝ)+1) / 1)
        (0 * (((0:ℕ):ℝ)+1)) (∑ i ∈ range 0, g i j) :=
  sparse_thresholds (L:=2) (α:=1) (ρ:=0) (by norm_num) (by norm_num) (by norm_num) g 0 x

theorem thresholds_history (g : ℕ → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    (∀ y, l1Objective 2 1 1 g 5 x ≤ l1Objective 2 1 1 g 5 y) ↔
      ∀ j, x j = softThreshold (2 * Real.sqrt (((5:ℕ):ℝ)+1) / 1)
        (1 * (((5:ℕ):ℝ)+1)) (∑ i ∈ range 5, g i j) :=
  sparse_thresholds (L:=2) (α:=1) (ρ:=1) (by norm_num) (by norm_num) (by norm_num) g 5 x

theorem sparse_empty (g : ℕ → Fin 1 → ℝ) :
    let θ := fun j => ∑ i ∈ range 0, g i j
    let x := fun j => -1 * Real.sign (θ j) *
      max (|θ j| - 2 * (((0:ℕ):ℝ)+1)) 0 / (2 * Real.sqrt (((0:ℕ):ℝ)+1))
    (∀ y, l1Objective 2 1 2 g 0 x ≤ l1Objective 2 1 2 g 0 y) ∧
      ∀ u, (∀ y, l1Objective 2 1 2 g 0 u ≤ l1Objective 2 1 2 g 0 y) → u = x :=
  example_7_24 (L:=2) (α:=1) (ρ:=2) (by norm_num) (by norm_num) (by norm_num) g 0

theorem sparse_history (g : ℕ → Fin 5 → ℝ) :
    let θ := fun j => ∑ i ∈ range 3, g i j
    let x := fun j => -1 * Real.sign (θ j) *
      max (|θ j| - 1 * (((3:ℕ):ℝ)+1)) 0 / (2 * Real.sqrt (((3:ℕ):ℝ)+1))
    (∀ y, l1Objective 2 1 1 g 3 x ≤ l1Objective 2 1 1 g 3 y) ∧
      ∀ u, (∀ y, l1Objective 2 1 1 g 3 u ≤ l1Objective 2 1 1 g 3 y) → u = x :=
  example_7_24 (L:=2) (α:=1) (ρ:=1) (by norm_num) (by norm_num) (by norm_num) g 3

end Tests.OnlineSparseLeaderCanary
