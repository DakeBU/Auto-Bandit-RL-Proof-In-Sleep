import BanditRLProof.OnlineDiscreteOLO
import Tests.OnlineReversedBet
import Tests.OnlineTapePrice
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace Tests.OnlineDiscreteOLOCanary

open BanditRL.OnlineLower Tests.OnlineReversedBetCanary Tests.OnlineTapePriceCanary

theorem tie_choice (c : ℕ → ℝ) :
    tapeComparator 3 c 0 = 3 := by simp [tapeComparator,ktPrefix]

theorem left_choice :
    tapeComparator 5 (fun _ => -3) 1 = -5 := by norm_num [tapeComparator,ktPrefix]

theorem right_choice :
    tapeComparator 5 (fun _ => 3) 1 = 5 := by norm_num [tapeComparator,ktPrefix]

theorem zero_choice_check (c : ℕ → ℝ) (T : ℕ) :
    |tapeComparator 0 c T| = 0 := (tape_comparator _ le_rfl c T).1

theorem no_alignment_error :
    linearCost (fun _ _ => (1:ℝ)) (-(fun _ : ℕ => -3))
      (tapeComparator 2 (fun _ => -3) 1) 1 = 9 := by
  rw [reverse_regret _ _ (by norm_num)]
  norm_num [ktPrefix,linearRun]

theorem witness_endpoint (U : ℝ) (hu : 0 ≤ U) :
    ∃ g : ℕ → ℝ, (∀ t < 2, |g t| = 1) ∧ ∃ u : ℝ, |u| = U ∧
      2*U - 3/2 * (2/Real.sqrt 2+1) * Real.exp (2/2 + 31/10/2^3) + 1 ≤
        ∑ t ∈ range 2, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) := by
  have z : ∀ g : ℕ → ℝ, (∀ i < 2, ‖g i‖ ≤ 1) →
      linearCost (fun _ _ => (0:ℝ)) g 0 2 ≤ 1 := by simp [real_regret_sum,linearRun]
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_pow,mul_one] using
    discrete_olo_witness _ 2 1 (by decide) (by decide) (by decide) (by decide)
      1 1 (by norm_num) (by norm_num) z U hu

end Tests.OnlineDiscreteOLOCanary
