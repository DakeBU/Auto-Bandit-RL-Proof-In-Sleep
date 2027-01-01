import BanditRLProof.OnlineRoundedBias

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Bound the quartic correction and replace the integer price by a function of the target.
-/

noncomputable section
namespace BanditRL.OnlineLower

theorem quartic_cap (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    (roundedBias T A:ℝ)^4/(T:ℝ)^3 ≤ 1/16 := by
  have hT : (0:ℝ) < T := by
    exact_mod_cast (show 0 < T by have := horizon_minimum T A ha hu; omega)
  obtain ⟨h1,h2,_⟩ := eq_5_1 T A ha hu
  have h4 : ((T:ℝ) ^ (3/4:ℝ))^4 = (T:ℝ)^3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hT.le]
    norm_num
  have hs := pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
  rw [div_pow,h4] at hs
  exact (div_le_iff₀ (by positivity : 0 < (T:ℝ)^3)).2 (by linarith)

theorem exp_correction : Real.exp ((31/10:ℝ)/16) ≤ 4/3 := by
  have h := Real.add_one_le_exp (-((31/10:ℝ)/16))
  rw [Real.exp_neg] at h
  have hu : (3/4:ℝ) ≤ (Real.exp ((31/10:ℝ)/16))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hu
  norm_num at hu ⊢
  exact hu

theorem rounded_exponential (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    Real.exp (2*(roundedBias T A:ℝ)^2/T + 31/10*(roundedBias T A:ℝ)^4/(T:ℝ)^3) ≤
      4/3 * Real.exp (2*targetBias T A^2/T) := by
  have hm := (eq_5_1 T A ha hu).1
  have hn := pow_le_pow_left₀ (by positivity) hm 2
  have hq := quartic_cap T A ha hu
  rw [Real.exp_add,mul_comm (4/3:ℝ)]
  apply mul_le_mul _ _ (Real.exp_pos _).le (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans (Real.exp_le_exp.mpr ?_) exp_correction
    rw [mul_div_assoc]
    linarith

theorem rounded_price (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) (ε : ℝ) (he : 0 ≤ ε) :
    3*ε/2 * (2*(roundedBias T A:ℝ)/Real.sqrt T+1) *
      Real.exp (2*(roundedBias T A:ℝ)^2/T + 31/10*(roundedBias T A:ℝ)^4/(T:ℝ)^3) ≤
        4*ε * (2*targetBias T A/Real.sqrt T) * Real.exp (2*targetBias T A^2/T) := by
  have hq := (eq_5_1 T A ha hu).1
  have hx := (target_ratio T A ha hu).1
  have huq : 2*(roundedBias T A:ℝ)/Real.sqrt T ≤ 2*targetBias T A/Real.sqrt T :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hp : 0 ≤ 2*targetBias T A/Real.sqrt T := by linarith
  have hv := mul_le_mul
    (mul_le_mul_of_nonneg_left (show 2*(roundedBias T A:ℝ)/Real.sqrt T + 1 ≤
      2*(2*targetBias T A/Real.sqrt T) by linarith) (by positivity : 0 ≤ 3*ε/2))
    (rounded_exponential T A ha hu) (Real.exp_pos _).le (by positivity)
  exact hv.trans_eq (by ring)

end BanditRL.OnlineLower
