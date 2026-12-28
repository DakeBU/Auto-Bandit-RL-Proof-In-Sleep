import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Compute the two conditional score moments and bound the energy increase by the alignment loss of one coordinate pair.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def binaryEnergy (u s v : ℝ) : ℝ :=
  (1+u)/2 * (s+v/(1+u))^2 + (1-u)/2 * (s-v/(1-u))^2

theorem binary_center (u s v : ℝ) (hu : |u| ≤ 1/2) :
    (1+u)/2 * (s+v/(1+u)) + (1-u)/2 * (s-v/(1-u)) = s := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have hp : 0 < 1+u := by linarith
  have hn : 0 < 1-u := by linarith
  field_simp
  ring

theorem binary_energy_eq (u s v : ℝ) (hu : |u| ≤ 1/2) :
    binaryEnergy u s v = s^2 + v^2/(1-u^2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have hp : 0 < 1+u := by linarith
  have hn : 0 < 1-u := by linarith
  unfold binaryEnergy
  rw [show 1-u^2 = (1+u)*(1-u) by ring]
  field_simp
  ring

theorem tangent_chord (x y : ℝ) (hc : x^2+y^2 = 1) :
    y^2 ≤ 2*(1-x) := by
  nlinarith [sq_nonneg (1-x)]

theorem binary_energy_cost (m u s x y : ℝ) (hm : 0 < m) (hu : |u| ≤ 1/2)
    (hc : x^2+y^2 = 1) :
    3*m^2*(binaryEnergy u s (y/(2*m)) - s^2) ≤ 2*(1-x) := by
  have hs : 3/4 ≤ 1-u^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    nlinarith [mul_nonneg (show 0 ≤ 1/2-u by linarith) (show 0 ≤ 1/2+u by linarith)]
  have hp : 0 < 1-u^2 := by linarith
  rw [binary_energy_eq _ _ _ hu,add_sub_cancel_left]
  refine le_trans ?_ (tangent_chord x y hc)
  rw [← mul_div_assoc,div_pow,← mul_div_assoc,div_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (2*m*y))]

end BanditRLProof.RL.AngularLower
