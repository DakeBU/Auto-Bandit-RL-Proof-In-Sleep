import BanditRLProof.OnlineFairQuartic
import Tests.OnlineFairEntropy
import Tests.OnlineQuarticMargin
import Mathlib.Tactic

open BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineFairQuarticCanary

open BanditRL.OnlineBinomial Tests.OnlineFairEntropyCanary Tests.OnlineQuarticMarginCanary

theorem negative_offset :
    bernoulliKLCore (1/4) (1/2) ≤ 351/2560 := by
  have h := fair_kl_quartic (-1/4) (by norm_num)
  norm_num at h
  exact h

theorem positive_offset :
    bernoulliKLCore (3/4) (1/2) ≤ 351/2560 := by
  have h := fair_kl_quartic (1/4) (by norm_num)
  norm_num at h
  exact h

theorem both_endpoints :
    bernoulliKLCore 0 (1/2) ≤ 111/160 ∧ bernoulliKLCore 1 (1/2) ≤ 111/160 := by
  have l := fair_kl_quartic (-1/2) (by norm_num)
  have r := fair_kl_quartic (1/2) (by norm_num)
  norm_num at l r
  exact ⟨l,r⟩

theorem smaller_coefficient_fails :
    2 * (1/2:ℝ)^2 + 309/100 * (1/2:ℝ)^4 < bernoulliKLCore 1 (1/2) := by
  rw [unit_mass]
  linarith only [Real.log_two_gt_d9]

theorem positive_even_top : Real.exp (2 * bernoulliKLCore 1 (1/2)) ≤ Real.exp (111/80) := by
  have h := fair_kl_quartic_exp 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem positive_even_interior : Real.exp (4 * bernoulliKLCore (3/4) (1/2)) ≤ Real.exp (351/640) := by
  have h := fair_kl_quartic_exp 4 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem nonintegral_scale :
    Real.exp (3/2 * bernoulliKLCore (5/6) (1/2)) ≤ Real.exp (211/540) := by
  have h := fair_kl_quartic_exp (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Tests.OnlineFairQuarticCanary
