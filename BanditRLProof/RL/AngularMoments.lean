import BanditRLProof.RL.BinaryScoreEnergy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Transfer a derivative around the circle, bound a mixed term by squares and sum the incurred energy.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem angular_transfer (p q : ℝ → ℝ) (a : ℝ)
    (hd : ∀ z, HasDerivAt p (q z) z) (hq : Continuous q)
    (he : p (2*Real.pi) = p 0) :
    (∫ z in (0:ℝ)..(2*Real.pi), Real.cos (a-z) * p z) =
    ∫ z in (0:ℝ)..(2*Real.pi), Real.sin (a-z) * q z := by
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have h₁ : Continuous (fun z => Real.sin (a-z) * q z) := by fun_prop
  have h₂ : Continuous (fun z => Real.cos (a-z) * p z) := by fun_prop
  have deriv (z : ℝ) : HasDerivAt (fun t => Real.sin (a-t) * p t)
      (Real.sin (a-z)*q z - Real.cos (a-z)*p z) z := by
    convert ((Real.hasDerivAt_sin (a-z)).comp z ((hasDerivAt_id' z).const_sub a)).mul (hd z) using 1
    simp
    ring
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*Real.pi)
    (f := fun z => Real.sin (a-z) * p z)
    (f' := fun z => Real.sin (a-z)*q z - Real.cos (a-z)*p z)
    (fun z _ => deriv z) ((h₁.sub h₂).intervalIntegrable _ _)
  simp only [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    Real.sin_sub_two_pi, sub_zero, he, sub_self] at ht
  exact (sub_eq_zero.mp ht).symm

theorem weighted_mixed_term (b m y s : ℝ) :
    2*b*m*(y*s) ≤ b^2*y^2 + m^2*s^2 := by
  nlinarith only [sq_nonneg (b*y-m*s)]

theorem energy_prefix (m : ℝ) (n : ℕ) (r J : ℕ → ℝ)
    (hj : J 0 = 0) (hs : ∀ i < n, 3*m*(J (i+1)-J i) ≤ 4*r i) :
    3*m*J n ≤ 4*∑ i ∈ range n, r i := by
  have h := sum_le_sum (s := range n) fun i hi => hs i (mem_range.mp hi)
  rw [← mul_sum,← mul_sum,sum_range_sub,hj,sub_zero] at h
  exact h

end BanditRLProof.RL.AngularLower
