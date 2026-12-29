import BanditRLProof.OnlineTargetBias

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Separate the floor used for counting from the real target used in the exponent.
-/

noncomputable section
namespace BanditRL.OnlineLower

def roundedBias (T : ℕ) (A : ℝ) : ℕ :=
  ⌊targetBias T A⌋₊

theorem eq_5_1 (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    (roundedBias T A:ℝ) ≤ targetBias T A ∧
    targetBias T A ≤ (T:ℝ) ^ (3/4:ℝ)/2 ∧
    (T:ℝ) ^ (3/4:ℝ)/2 ≤ T/2 := by
  obtain ⟨hl,ht⟩ := target_interval T A ha hu
  have hT : (1:ℝ) ≤ T := by
    exact_mod_cast (show 1 ≤ T by have := horizon_minimum T A ha hu; omega)
  refine ⟨Nat.floor_le (by linarith : 0 ≤ targetBias T A),ht,?_⟩
  have hp := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (3/4:ℝ) ≤ 1)
  rw [Real.rpow_one] at hp
  exact div_le_div_of_nonneg_right hp (by norm_num)

theorem rounded_legal (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    0 < roundedBias T A ∧ 2*roundedBias T A ≤ T ∧
      targetBias T A - 1 ≤ (roundedBias T A:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := eq_5_1 T A ha hu
  have ht := (target_interval T A ha hu).1
  have hp : 1 ≤ roundedBias T A := Nat.le_floor (by simpa using ht)
  have hc : 2*(roundedBias T A:ℝ) ≤ T := by linarith
  exact ⟨hp,by exact_mod_cast hc,by
    unfold roundedBias
    linarith [Nat.lt_floor_add_one (targetBias T A)]⟩

theorem target_ratio (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    1 ≤ 2*targetBias T A / Real.sqrt T ∧
      2*targetBias T A / Real.sqrt T = Real.sqrt (2*A-1) := by
  have hT : (0:ℝ) < T := by
    exact_mod_cast (show 0 < T by have := horizon_minimum T A ha hu; omega)
  have hr := Real.sqrt_pos_of_pos hT
  have he : 2*targetBias T A / Real.sqrt T = Real.sqrt (2*A-1) := by
    unfold targetBias
    field_simp
  refine ⟨?_,he⟩
  rw [he]
  simpa using Real.sqrt_le_sqrt (show 1 ≤ 2*A-1 by linarith)

theorem target_exponent (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    2*targetBias T A^2/T = A-1/2 := by
  have hT : (0:ℝ) < T := by
    exact_mod_cast (show 0 < T by have := horizon_minimum T A ha hu; omega)
  unfold targetBias
  rw [mul_pow,div_pow,Real.sq_sqrt hT.le,Real.sq_sqrt (by linarith : 0 ≤ 2*A-1)]
  field_simp

end BanditRL.OnlineLower
