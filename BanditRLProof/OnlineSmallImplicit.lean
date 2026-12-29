import BanditRLProof.OnlineSmallRoot

/-!
Francesco Orabona, arXiv 1912.13213v10, Lemma 4.29 and Theorem 4.30, pp. 19–20, 40 and 43–45.
Use the scalar comparisons with coefficient 4sD² and offset zero. The result allows either loss total to vanish.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem implicit_regret (D s X C : ℝ) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hx : 0 ≤ X) (hc : 0 ≤ C) (h : X - C ≤ 2*D*Real.sqrt (s*X)) :
    X - C ≤ 4*s*D^2 + 2*D*Real.sqrt (s*C) := by
  have factor (y : ℝ) : Real.sqrt (4*s*D^2*y) = 2*D*Real.sqrt (s*y) := by
    rw [show 4*s*D^2*y = (2*D)^2*(s*y) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have ha : 0 ≤ 4*s*D^2 := by positivity
  have hx' : X - Real.sqrt (4*s*D^2*X+0) ≤ C := by
    rw [add_zero,factor]
    linarith
  have h' := (root_barrier _ _ _ _ ha le_rfl hc hx hx').trans
    (root_relax _ _ _ ha le_rfl hc)
  rw [zero_add,factor] at h'
  linarith

end BanditRL.OnlineSmallLoss
