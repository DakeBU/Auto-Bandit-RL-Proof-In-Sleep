import BanditRLProof.OnlineFenchelPower

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelPowerCanary

theorem negative_slope :
    fenchelConjugate (positivePower 3) (-7) = 0 ∧ positivePower 3 (-1) = ⊤ := by
  refine ⟨?_,by norm_num [positivePower]⟩
  simpa using (half_line_power_conjugate 3 (by norm_num) (-7)).1

theorem zero_optimizer (p : ℝ) (hp : 1 < p) :
    (inner ℝ (0:ℝ) (0:ℝ) : EReal) - positivePower p 0 =
      fenchelConjugate (positivePower p) 0 := by
  have h := ((half_line_power_conjugate p hp 0).2 le_rfl).2
  have ht : 0 < 1 / (p-1) := one_div_pos.mpr (sub_pos.mpr hp)
  simpa only [Real.zero_rpow ht.ne'] using h

theorem squared_case (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fenchelConjugate (positivePower 2) y = ((y^2 / 2 : ℝ) : EReal) ∧
    x*y ≤ x^2/2 + y^2/2 := by
  constructor
  · have h := (half_line_power_conjugate 2 (by norm_num) y).1
    norm_num [hy.not_gt,Real.rpow_two] at h
    exact h
  · simpa only [Real.rpow_two] using
      young_from_half_line 2 2 (by norm_num) (by norm_num) (by norm_num) x y hx hy

end Tests.OnlineFenchelPowerCanary
