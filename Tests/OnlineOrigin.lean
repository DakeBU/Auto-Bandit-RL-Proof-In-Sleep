import BanditRLProof.OnlineOrigin
import Tests.OnlineOriginCost
import Tests.OnlineOriginProbe
import Mathlib.Tactic

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tests.OnlineOriginCanary

open BanditRL.OnlineOrigin Tests.OnlineOriginCostCanary Tests.OnlineOriginProbeCanary

theorem one_step (g : ℕ → ℝ) (hg : ∀ i < 1, ‖g i‖ ≤ 2) :
    linearCost (fun _ _ => (3:ℝ)) g 0 1 ≤ 6 := by
  have h := (abs_le.mp (show |g 0| ≤ 2 from hg 0 (by decide))).2
  rw [null_cost]
  norm_num [linearRun,show ∀ a b : ℝ, inner ℝ a b = b * a from fun _ _ => rfl]
  linarith

theorem one_step_scale (g : ℕ → ℝ) :
    linearRun (originFraction (fun _ _ => 3) 6) g 0 = 1/2 := by
  rw [strict_fraction,first_round]
  norm_num [linearRun]

theorem no_budget_pol (A : LinearPolicy (E := ℝ)) (T : ℕ)
    (hs : ∀ z : ℕ → ℝ, (∀ i < T, ‖z i‖ ≤ 2) → linearCost A z 0 T ≤ 0)
    (g : ℕ → ℝ) :
    linearCost A g 0 0 ≤ 0 :=
  prefix_from_terminal A T 2 (by norm_num) 0 hs g 0 (Nat.zero_le _) (by simp)

theorem terminal_only (g : ℕ → ℝ) :
    ‖linearRun (originFraction (fun _ _ => 3) 6) g 0‖ ≤ (1:ℝ)/2 :=
  (terminal_fraction (fun _ _ => (3:ℝ)) 1 2 (by norm_num) 6 one_step g 0
    (by decide) (by simp)).2

theorem empty_time :
    ∃ β : LinearPolicy (E := ℝ), ∀ g : ℕ → ℝ, ∀ t < 0, (∀ i < t, ‖g i‖ ≤ 2) →
      0 ≤ -1 - linearCost (fun _ _ => 0) g 0 t ∧
      linearRun (fun _ _ => 0) g t =
        (-1 - linearCost (fun _ _ => 0) g 0 t) • linearRun β g t ∧
      ‖linearRun β g t‖ ≤ 1/2 := by
  let ε : ℕ → ℝ := fun t => if t = 0 then -1 else 0
  have h (t : ℕ) (ht : 1 ≤ t) : ε t = 0 := if_neg (by omega)
  refine theorem_5_7 (fun _ _ => (0:ℝ)) 2 (by norm_num) ε
    (fun t ht => (h t ht).symm.le) ?_ ?_ 0
  · intro t ht u hu _
    rw [h t ht,h u hu]
  · intro t ht g _
    simp [h t ht,null_cost,linearRun]

theorem two_dimensions (T : ℕ) :
    ∃ β : LinearPolicy (E := EuclideanSpace ℝ (Fin 2)),
      ∀ g : ℕ → EuclideanSpace ℝ (Fin 2), ∀ t < T, (∀ i < t, ‖g i‖ ≤ 1) →
        ‖linearRun β g t‖ ≤ 1 := by
  obtain ⟨β,h⟩ := theorem_5_7 (fun _ _ => (0:EuclideanSpace ℝ (Fin 2))) 1
    (by norm_num) (fun _ => 0) (by simp) (fun _ _ _ _ _ => le_rfl)
    (by intro t ht g hg; simp [null_cost,linearRun]) T
  exact ⟨β,fun g t ht hg => by simpa using (h g t ht hg).2.2⟩

end Tests.OnlineOriginCanary
