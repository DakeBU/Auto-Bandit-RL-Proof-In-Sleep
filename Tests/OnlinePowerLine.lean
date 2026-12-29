import BanditRLProof.OnlinePowerLine
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlinePowerLineCanary

theorem endpoint_slope : HasDerivAt (fun z : ℝ => |z| ^ ((2:ℝ)-2) * z) 1 0 := by
  simpa [show (2:ℝ)-1 = 1 by norm_num] using weight_derivative (p := 2) (by norm_num) 0

theorem fractional_origin :
    HasDerivAt (fun z : ℝ => |z| ^ ((5:ℝ)/2-2) * z) 0 0 := by
  have he : (0:ℝ) ^ ((5:ℝ)/2-2) = 0 := Real.zero_rpow (by norm_num)
  simpa only [abs_zero,he,mul_zero] using weight_derivative (p := 5/2) (by norm_num) 0

theorem zero_line {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    (h : I → ℝ) :
    HasDerivAt (fun s : ℝ => powerEnergy p (s • h)) 0 0 := by
  simpa [powerSlope] using (line_power hp 0 h 0).1

end Tests.OnlinePowerLineCanary
