import BanditRLProof.OnlineCurvedDomain
import BanditRLProof.OnlineSelfEnergy
import BanditRLProof.OnlineGuessingLogarithm

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8, Definition 4.26 and Problem 4.3, pp. 37–38, 43–45, 49.
Split the analysis at the floor of a threshold chosen using comparator cost. Late rounds can be paid for with played loss.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def lossBoundary (μ s M : ℝ) : ℝ :=
  (1 + 2*s/μ) * (1+M)

theorem loss_boundary_one (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (M : ℝ) (hM : 0 ≤ M) :
    1 ≤ lossBoundary μ s M := by
  unfold lossBoundary
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right hM)

theorem late_loss_charge (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (M : ℝ) (hM : 0 ≤ M)
    (j : ℕ) (x z : ℝ) (hz : 0 ≤ z) (he : x^2 ≤ 2*s*z)
    (hcut : ⌊lossBoundary μ s M⌋₊ ≤ j) :
    x^2 / (2*μ*((j:ℝ)+1)) ≤ z / (2*(1+M)) := by
  have h₁ : lossBoundary μ s M < (j : ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left
      (show (⌊lossBoundary μ s M⌋₊ : ℝ) ≤ j by exact_mod_cast hcut) 1)
  have h₂ : 2*s*(1+M) ≤ μ*((j:ℝ)+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁.le hm.le)
    unfold lossBoundary
    have e : μ * ((1+2*s/μ)*(1+M)) = (μ+2*s)*(1+M) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm.le) (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ 2*s*z * (2*(1+M)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (2*z) * (2*s*(1+M)) := by ring
    _ ≤ (2*z) * (μ*((j:ℝ)+1)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem two_loss_charges (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (G M : ℝ) (hM : 0 ≤ M)
    (j : ℕ) (x z : ℝ) (hz : 0 ≤ z) (he : x^2 ≤ 2*s*z) (hg : x^2 ≤ G^2) :
    x^2 / (2*μ*((j:ℝ)+1)) ≤
      (if j < ⌊lossBoundary μ s M⌋₊ then G^2 / (2*μ*((j:ℝ)+1)) else 0) + z / (2*(1+M)) := by
  split
  · exact (div_le_div_of_nonneg_right hg (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · rename_i hn
    rw [zero_add]
    exact late_loss_charge μ s hm hs M hM j x z hz he (le_of_not_gt hn)

end BanditRL.OnlineSubgradientPolicy
