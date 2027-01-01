import BanditRLProof.OnlineSelfEnergy
import BanditRLProof.OnlineAdaptiveOSD
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Lemma 4.29 and Theorem 4.30, pp. 19–20, 40 and 43–45.
Both inequalities of Lemma 4.29. Complete the square only when the difference from the comparator is nonnegative. The book leaves the proof to the reader.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem root_barrier (a b c x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (h : x - Real.sqrt (a*x+b) ≤ c) :
    x ≤ a/2 + c + Real.sqrt (a^2/4 + b + a*c) := by
  rcases le_total x c with hxc | hcx
  · linarith [Real.sqrt_nonneg (a^2/4+b+a*c)]
  have h1 : x-c ≤ Real.sqrt (a*x+b) := by linarith
  have h2 : (x-c)^2 ≤ a*x+b :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hcx) h1 2).trans_eq
      (Real.sq_sqrt (by positivity))
  by_contra! hbig
  have h3 : Real.sqrt (a^2/4+b+a*c) < x-c-a/2 := by linarith
  have h4 := mul_self_lt_mul_self (Real.sqrt_nonneg _) h3
  nlinarith [Real.sq_sqrt (show 0 ≤ a^2/4+b+a*c by positivity)]

theorem root_relax (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a/2 + c + Real.sqrt (a^2/4 + b + a*c) ≤ a + c + Real.sqrt (b + a*c) := by
  have h : Real.sqrt (a^2/4+b+a*c) ≤ a/2 + Real.sqrt (b+a*c) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ b+a*c by positivity),
      mul_nonneg ha (Real.sqrt_nonneg (b+a*c))]
  linarith

end BanditRL.OnlineSmallLoss
