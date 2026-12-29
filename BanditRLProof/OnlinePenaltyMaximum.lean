import BanditRLProof.OnlinePenaltyPoint

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 58.
Prove global maximality and uniqueness by comparing two values of the objective.
-/

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def penaltyObjective (a x : ℝ) : ℝ :=
  a*x - x*Real.exp (x^2/2)

theorem penalty_gap (a z x : ℝ) (hx : 0 ≤ x)
    (h : (1+z^2)*Real.exp (z^2/2) = a) :
    Real.exp (z^2/2) * ((x-z)^2*(x+2*z)/2) ≤
      penaltyObjective a z - penaltyObjective a x := by
  have htan := Real.add_one_le_exp (x^2/2-z^2/2)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at htan
  unfold penaltyObjective
  rw [← h]
  linarith only [mul_le_mul_of_nonneg_left htan hx]

theorem penalty_argmax (a : ℝ) (ha : 1 ≤ a) (x : ℝ) (hx : 0 ≤ x) :
    penaltyObjective a x ≤ penaltyObjective a (Real.sqrt (2*penaltyLevel a-1)) := by
  have h := penalty_gap a _ x hx (penalty_stationary a ha)
  exact sub_nonneg.mp (le_trans (by positivity) h)

theorem penalty_unique (a : ℝ) (ha : 1 ≤ a) (x : ℝ) (hx : 0 ≤ x) :
    penaltyObjective a x = penaltyObjective a (Real.sqrt (2*penaltyLevel a-1)) ↔
      x = Real.sqrt (2*penaltyLevel a-1) := by
  let z := Real.sqrt (2*penaltyLevel a-1)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  constructor
  · intro h
    change x = z
    by_contra hne
    have hp : 0 < x+2*z := by
      rcases lt_or_gt_of_ne hne with he | he <;> linarith
    have hp' : 0 < (x-z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hgap := penalty_gap a z x hx (penalty_stationary a ha)
    have pos : 0 < Real.exp (z^2/2) * ((x-z)^2*(x+2*z)/2) := by positivity
    change penaltyObjective a x = penaltyObjective a z at h
    linarith
  · rintro rfl
    rfl

theorem penalty_max_value (a : ℝ) (ha : 1 ≤ a) :
    penaltyObjective a (Real.sqrt (2*penaltyLevel a-1)) =
      a * Real.sqrt (2*penaltyLevel a-1) * (1 - 1/(2*penaltyLevel a)) := by
  have hw := (penalty_threshold a (by linarith)).mpr ha
  have hw' : 0 < penaltyLevel a := by linarith
  have eq := penalty_stationary a ha
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2*penaltyLevel a-1)] at eq
  unfold penaltyObjective
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2*penaltyLevel a-1)]
  have hE : Real.exp ((2*penaltyLevel a-1)/2) = a/(2*penaltyLevel a) := by
    apply (eq_div_iff (by positivity : (2:ℝ)*penaltyLevel a ≠ 0)).mpr
    linarith
  rw [hE]
  ring

end BanditRL.OnlineLower
