import BanditRLProof.OnlineSupportSlopes

open Set
open BanditRL.OnlineConvex

namespace Tests.OnlineSupportSlopesCanary

theorem zero_endpoints (u v : ℝ → ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t)
    (hl : v 0 = 0) (hr : v 1 = 0) : LipschitzOnWith 0 u (Icc 0 1) := by
  simpa [hl,hr] using (support_control u v h).2

theorem reverse_secant : min (2:ℝ) 0 ≤ slope (fun t : ℝ => t^2) 1 0 ∧
    slope (fun t : ℝ => t^2) 1 0 ≤ max 2 0 := by
  have h (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      s^2 + (2*s)*(t-s) ≤ t^2 := by nlinarith [sq_nonneg (t-s)]
  simpa only [mul_zero,mul_one] using support_secant (fun t => t^2) (fun t => 2*t) h 1 0
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) zero_ne_one

end Tests.OnlineSupportSlopesCanary
