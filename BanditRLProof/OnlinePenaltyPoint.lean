import BanditRLProof.OnlineLambertOrder

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 58.
Solve the stationarity equation and identify the endpoint of the parameter range.
-/

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def penaltyLevel (a : ℝ) : ℝ :=
  lambertW (a * Real.sqrt (Real.exp 1)/2).toNNReal

theorem penalty_equation (a : ℝ) (ha : 0 ≤ a) :
    penaltyLevel a * Real.exp (penaltyLevel a) = a * Real.sqrt (Real.exp 1)/2 := by
  unfold penaltyLevel
  rw [(lambertW_spec _).1,Real.coe_toNNReal _ (by positivity)]

theorem penalty_threshold (a : ℝ) (ha : 0 ≤ a) :
    1/2 ≤ penaltyLevel a ↔ 1 ≤ a := by
  have h : 0 ≤ penaltyLevel a := (lambertW _).property
  rw [← product_exp_order _ _ (by norm_num) h,penalty_equation a ha,root_e_eq]
  have e := Real.exp_pos (1/2)
  constructor
  · intro ht
    exact le_of_mul_le_mul_right (by linarith) e
  · intro ht
    linarith [mul_le_mul_of_nonneg_right ht e.le]

theorem penalty_stationary (a : ℝ) (ha : 1 ≤ a) :
    (1 + (Real.sqrt (2*penaltyLevel a-1))^2) *
      Real.exp ((Real.sqrt (2*penaltyLevel a-1))^2/2) = a := by
  have hw := (penalty_threshold a (by linarith)).mpr ha
  have he := penalty_equation a (by linarith)
  rw [root_e_eq] at he
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2*penaltyLevel a-1),
    show (2*penaltyLevel a-1)/2 = penaltyLevel a-1/2 by ring, Real.exp_sub]
  field_simp
  linarith

end BanditRL.OnlineLower
