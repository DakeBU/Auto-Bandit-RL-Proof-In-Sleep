import BanditRLProof.OnlineScaledPeak
import Tests.OnlineScaledSigns
import Tests.OnlineScaledFraction
import Mathlib.Tactic

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineScaledPeakCanary

open BanditRL.OnlineKT Tests.OnlineScaledSignsCanary Tests.OnlineScaledFractionCanary

theorem empty_rate (c : ℕ → ℝ) :
    fixedFactor c 0 (empiricalRate c 0 2) = bestFactor (fun i => c i/2) 0 :=
  empirical_factor c 0 2 (by norm_num)

theorem reflected_edge :
    bernoulliKLCore 0 (1/2) = bernoulliKLCore 1 (1/2) := by
  convert fair_offset_reflection (-1/2) using 1 <;> norm_num

theorem double_edge :
    Real.exp (2*bernoulliKLCore (0:ℝ) (1/2)) = 4 := by
  have h := (empirical_kl_count (fun _ => -3) 2 3 (by norm_num)
    (by norm_num) (by simp)).2
  norm_num [empiricalRate,ktPrefix,fixedFactor] at h
  exact h.symm

theorem absolute_balance :
    fixedFactor (fun t => if t = 0 then (1:ℝ) else -1) 2 0 =
      Real.exp (2*bernoulliKLCore (1/2) (1/2)) := by
  norm_num [fixedFactor,bernoulliKLCore]

theorem signed_odd :
    fixedFactor (fun t => if t = 0 then (2:ℝ) else -2) 3 (-1/6) =
      Real.exp (3*bernoulliKLCore (2/3) (1/2)) := by
  have h := empirical_kl_abs (fun t => if t = 0 then 2 else -2) 3 2 (by norm_num)
    (by norm_num) (by intro i _; by_cases e : i = 0 <;> simp [e])
  norm_num [empiricalRate,ktPrefix,sum_range_succ] at h ⊢
  exact h

end Tests.OnlineScaledPeakCanary
