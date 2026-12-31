import BanditRLProof.OnlineShrinkage

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 117–118, with the absolute value subdifferential on p. 18.
Use the supporting inequality to prove the exact scalar minimizer and its uniqueness.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def absCost (a b θ z : ℝ) : ℝ := a / 2 * z^2 + b * |z| + θ * z

theorem abs_cost_growth {a b θ x v : ℝ} (hb : 0 ≤ b)
    (hv : v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) x)
    (hz : a * x + b * v + θ = 0) (y : ℝ) :
    absCost a b θ x + a / 2 * (y-x)^2 ≤ absCost a b θ y := by
  have hi := hv y
  rw [← EReal.coe_add] at hi
  change (((|x| + (y-x)*v : ℝ) : EReal)) ≤ ((|y| : ℝ) : EReal) at hi
  have h := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hi) hb
  unfold absCost
  nlinarith only [h,congrArg (fun z : ℝ => z*(y-x)) hz]

theorem threshold_growth {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (θ y : ℝ) :
    let x := softThreshold a b θ
    absCost a b θ x + a / 2 * (y-x)^2 ≤ absCost a b θ y := by
  intro x
  obtain ⟨v,hv,hz⟩ := threshold_stationary ha hb θ
  exact abs_cost_growth hb hv hz y

theorem threshold_characterization {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (θ x : ℝ) :
    (∀ y, absCost a b θ x ≤ absCost a b θ y) ↔ x = softThreshold a b θ := by
  constructor
  · intro hx
    by_contra ne
    have h := threshold_growth ha hb θ x
    have hp := mul_pos (half_pos ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    dsimp only at h
    linarith [hx (softThreshold a b θ)]
  · rintro rfl y
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos ha).le (sq_nonneg _))).trans
      (threshold_growth ha hb θ y)

theorem threshold_optimality {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (θ x : ℝ) :
    (∀ y, absCost a b θ x ≤ absCost a b θ y) ↔
      ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) x,
        a * x + b * v + θ = 0 := by
  constructor
  · intro hx
    rw [(threshold_characterization ha hb θ x).mp hx]
    exact threshold_stationary ha hb θ
  · rintro ⟨v,hv,hz⟩ y
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos ha).le (sq_nonneg _))).trans
      (abs_cost_growth hb hv hz y)

end BanditRL.OnlineLearning.Leader
