import BanditRLProof.OnlineLinearLower
import Tests.OnlineSignTape
import Tests.OnlineEndpointRegret
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineLinearLowerCanary

open BanditRL.OnlineLower Tests.OnlineSignTapeCanary Tests.OnlineEndpointRegretCanary

theorem first_bit (w w' : Fin 2 → Bool) (A : LinearPolicy (E := ℝ)) :
    linearRun A (signTape (1:ℝ) 1 w) 0 = linearRun A (signTape (1:ℝ) 1 w') 0 :=
  sign_run_prior _ _ _ 2 0 w w' (by intro j hj; exact False.elim (Fin.not_lt_zero j hj))

theorem every_policy (A : LinearPolicy (E := ℝ)) (n : ℕ) :
    ∃ g : ℕ → ℝ, (∀ t < n, ‖g t‖ = 1) ∧ ∃ y ∈ shifted.carrier,
      Real.sqrt 2 * 1 * 3 * Real.sqrt (n:ℝ) / 4 ≤ linearCost A g y n := by
  rw [← diameter]
  exact signed_olo_lower shifted isCompact_Icc.isBounded (by rw [diameter]; norm_num) A 1 (by norm_num) n

theorem feasible_midpoint (n : ℕ) :
    ∃ g : ℕ → ℝ, (∀ t < n, ‖g t‖ ≤ 1 ∧ linearRun midpoint g t ∈ shifted.carrier) ∧
      ∃ y ∈ shifted.carrier, Real.sqrt 2 * 1 * 3 * Real.sqrt (n:ℝ) / 4 ≤
        (∑ t ∈ range n, inner ℝ (g t) (linearRun midpoint g t)) -
        ∑ t ∈ range n, inner ℝ (g t) y := by
  rw [← diameter]
  exact theorem_5_1 shifted isCompact_Icc.isBounded (by rw [diameter]; norm_num) midpoint legal 1 (by norm_num) n

theorem zero_horizon (g : ℕ → ℝ) : linearCost midpoint g 2 0 = 0 := by
  simp [linearCost,BanditRL.OnlineLearning.comparatorRegret]

theorem two_round_witness :
    ∃ g : ℕ → ℝ, (∀ t < 2, ‖g t‖ = 1) ∧ ∃ y ∈ shifted.carrier,
      3/2 ≤ linearCost midpoint g y 2 := by
  have he := every_policy midpoint 2
  obtain ⟨g,hg,y,hy,hr⟩ := he
  norm_num at hr
  exact ⟨g,hg,y,hy,by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]⟩

end Tests.OnlineLinearLowerCanary
