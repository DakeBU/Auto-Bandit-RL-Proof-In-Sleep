import BanditRLProof.OnlineScaledFraction
import Tests.OnlineScaledSigns
import Mathlib.Tactic

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineScaledFractionCanary

open BanditRL.OnlineKT Tests.OnlineScaledSignsCanary

theorem odd_fraction : empiricalRate (fun t => if t = 0 then -2 else 2) 3 2 = 1/6 := by
  norm_num [empiricalRate,ktPrefix,sum_range_succ]

theorem all_positive :
    fixedFactor (fun _ => 3) 3 (empiricalRate (fun _ => 3) 3 3) = 8 := by
  norm_num [empiricalRate,ktPrefix,fixedFactor]

theorem all_negative :
    fixedFactor (fun _ => -3) 3 (empiricalRate (fun _ => -3) 3 3) = 8 := by
  norm_num [empiricalRate,ktPrefix,fixedFactor]

theorem balanced_product :
    fixedFactor (fun t => if t = 0 then -3 else 3) 2 0 = 1 := by
  simp [fixedFactor]

theorem losing_product :
    fixedFactor (fun _ => -3) 2 (1/3) = 0 := by
  norm_num [fixedFactor]

theorem no_capital :
    IsGreatest ((fun z => (0:ℝ) * fixedFactor (fun _ => 3) 1 z) '' Set.Icc (-1/3) (1/3))
      (0 * fixedFactor (fun _ => 3) 1 (empiricalRate (fun _ => 3) 1 3)) :=
  (scaled_maximum (fun _ => 3) 1 3 (by norm_num) le_rfl (by simp) 0 le_rfl).2

end Tests.OnlineScaledFractionCanary
