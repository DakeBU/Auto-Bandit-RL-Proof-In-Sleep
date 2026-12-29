import BanditRLProof.OnlineDualLower
import Tests.OnlineDualPlay
import Tests.OnlineDualEndpoints
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineDualLowerCanary

open BanditRL.OnlineLower Tests.OnlineDualPlayCanary Tests.OnlineDualEndpointsCanary

theorem disconnected_set (A : (t : ℕ) → (Fin t → (ℝ →L[ℝ] ℝ)) → ℝ) (n : ℕ) :
    ∃ g : ℕ → ℝ →L[ℝ] ℝ, (∀ t < n, ‖g t‖ = 1) ∧ ∃ y ∈ ({(4:ℝ),1} : Set ℝ),
      Real.sqrt 2 * 1 * Metric.diam ({(4:ℝ),1} : Set ℝ) * Real.sqrt (n:ℝ) / 4 ≤
        comparatorRegret (fun t x => g t x) (dualPlay A g) y n := by
  have hc : IsCompact ({(4:ℝ),1} : Set ℝ) := (Set.finite_singleton (1:ℝ)).insert 4 |>.isCompact
  have hd := Metric.dist_le_diam_of_mem hc.isBounded (show (4:ℝ) ∈ ({(4:ℝ),1} : Set ℝ) by simp)
    (show (1:ℝ) ∈ ({(4:ℝ),1} : Set ℝ) by simp)
  exact dual_compact_witness _ hc ⟨4,by simp⟩
    (lt_of_lt_of_le (dist_pos.mpr (by norm_num : (4:ℝ) ≠ 1)) hd) A 1 (by norm_num) n

theorem off_center_interval (n : ℕ) (hn : 0 < n) :
    ∃ g : ℕ → ℝ →L[ℝ] ℝ, (∀ t < n, ‖g t‖ ≤ 0 ∧
      dualPlay (fun _ _ => (2:ℝ)) g t ∈ Set.Icc (1:ℝ) 4) ∧
      ∃ y ∈ Set.Icc (1:ℝ) 4, 0 ≤ comparatorRegret (fun t x => g t x) (dualPlay (fun _ _ => 2) g) y n := by
  have hb : Bornology.IsBounded (Set.Icc (1:ℝ) 4) := isCompact_Icc.isBounded
  have hd := Metric.dist_le_diam_of_mem hb
    (show (1:ℝ) ∈ Set.Icc (1:ℝ) 4 by norm_num)
    (show (4:ℝ) ∈ Set.Icc (1:ℝ) 4 by norm_num)
  simpa using problem_5_2 (Set.Icc (1:ℝ) 4) ⟨1,by norm_num⟩ hb
    ⟨isClosed_Icc,convex_Icc _ _⟩ (lt_of_lt_of_le (dist_pos.mpr (by norm_num : (1:ℝ) ≠ 4)) hd)
    (fun _ _ => 2) (by intros; norm_num) 0 le_rfl n hn

theorem max_ball (A : (t : ℕ) → (Fin t → ((ℝ × ℝ) →L[ℝ] ℝ)) → ℝ × ℝ)
    (ha : ∀ t p, A t p ∈ Metric.closedBall ((1,3) : ℝ × ℝ) 2) :
    ∃ g : ℕ → (ℝ × ℝ) →L[ℝ] ℝ, (∀ t < 4, ‖g t‖ ≤ 1 ∧
      dualPlay A g t ∈ Metric.closedBall ((1,3) : ℝ × ℝ) 2) ∧
      ∃ y ∈ Metric.closedBall ((1,3) : ℝ × ℝ) 2,
        2 * Real.sqrt 2 ≤ comparatorRegret (fun t x => g t x) (dualPlay A g) y 4 := by
  let c : ℝ × ℝ := (1,3)
  have he : Metric.diam (Metric.closedBall c 2) = 4 := by
    rw [Metric.diam_closedBall_eq c (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hw := problem_5_2 (Metric.closedBall c 2) ⟨c,Metric.mem_closedBall_self (by norm_num)⟩
    Metric.isBounded_closedBall ⟨Metric.isClosed_closedBall,convex_closedBall c 2⟩
    (by rw [he]; norm_num) A ha 1 (by norm_num) 4 (by norm_num)
  rw [he] at hw
  have h2 : Real.sqrt (4:ℝ) = 2 := by norm_num
  have hc : Real.sqrt 2 * 1 * 4 * Real.sqrt ((4 : ℕ):ℝ) / 4 = 2 * Real.sqrt 2 := by
    push_cast
    rw [h2]
    ring
  rw [hc] at hw
  exact hw

end Tests.OnlineDualLowerCanary
