import BanditRLProof.OnlineScaledSigns
import Mathlib.Tactic

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineScaledSignsCanary

open BanditRL.OnlineKT

theorem no_time (c : ℕ → ℝ) : ktPrefix (fun i => c i/0) 0 = 0 := by
  simp [ktPrefix]

theorem zero_scale (c : ℕ → ℝ) (T : ℕ) : ktPrefix (fun i => c i/0) T = 0 := by
  rw [rescale_prefix,div_zero]

theorem rate_at_boundary : (1:ℝ)/3 ∈ Set.Icc (-1/3:ℝ) (1/3) := by
  rw [rescale_range 3 _ (by norm_num : (0:ℝ) < 3)]
  norm_num

theorem outside : (2:ℝ)/5 ∉ Set.Icc (-1/3:ℝ) (1/3) := by
  rw [rescale_range 3 _ (by norm_num : (0:ℝ) < 3)]
  norm_num

theorem constant_count :
    ktPrefix (fun _ => -2) 3 = -6 := by
  rw [binary_prefix_eq_count _ _ 2 (by simp)]
  norm_num

theorem forbidden_factor :
    fixedFactor (fun _ => -3) 1 (2/5) < 0 := by
  norm_num [fixedFactor]

end Tests.OnlineScaledSignsCanary
