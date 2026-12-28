import BanditRLProof.OnlineOffsetWindow
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace Tests.OnlineOffsetWindowCanary

open BanditRL.OnlineLower

theorem flat_gap :
    bernoulliKLCore (1/2+0) (1/2) ≤ bernoulliKLCore (1/2+1/2) (1/2) :=
  fair_gap_mono 0 (1/2) le_rfl (by norm_num) le_rfl

theorem no_coins (c : ℕ → ℝ) : |ktPrefix c 0| ≤ 2*0 := by
  simpa using scaled_prefix_cap 0 2 (by norm_num) c (by simp)

theorem mixed_prefix : ktPrefix (fun i => if i = 0 then -3 else 3) 3 = 3 := by
  norm_num [ktPrefix, sum_range_succ]

theorem both_endpoints (T : ℕ) : |ktPrefix (fun _ => -3) T| = 3*T := by
  simp [ktPrefix,abs_mul,mul_comm]

theorem negative_bound :
    (1:ℝ)/2 ≤ |ktPrefix (fun _ => -2) 2|/(2*2*2) ∧
      |ktPrefix (fun _ => -2) 2|/(2*2*2) ≤ 1/2 := by
  simpa using offset_window 2 1 (by decide) 2 (by norm_num) (fun _ => -2)
    (by simp) (by norm_num [ktPrefix,sum_range_succ])

end Tests.OnlineOffsetWindowCanary
