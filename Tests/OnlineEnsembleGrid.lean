import BanditRLProof.OnlineEnsembleGrid

namespace Tests.OnlineEnsembleGridCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy BanditRL.OnlineEnsemble

theorem triple_round :
    (3:ℝ) ≤ 2 ^ ⌈Real.logb 2 3⌉₊ ∧ (2:ℝ) ^ ⌈Real.logb 2 3⌉₊ < 2 * 3 :=
  grid_round (by norm_num)

theorem height_one_exact : gridDepth 1 = 0 := by
  simp [gridDepth, Real.logb]

theorem height_four_ceiling :
    (2:ℝ) ≤ 2 ^ gridDepth 4 ∧ (2:ℝ) ^ (gridDepth 4 + 1) < 8 := by
  have h := grid_height (T := 4) (by norm_num)
  norm_num at h
  exact h

theorem height_four_exact : gridDepth 4 = 1 := by
  obtain ⟨h,k⟩ := height_four_ceiling
  by_contra hne
  by_cases he : gridDepth 4 = 0
  · norm_num [he] at h
  · have hu : 3 ≤ gridDepth 4 + 1 := by omega
    have h8 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu
    norm_num at h8
    linarith

theorem cover_outer_limit :
    ∃ j : Fin (gridDepth 4 + 1), (2:ℝ) ≤ gridRadius 1 j.val ∧ gridRadius 1 j.val ≤ max (2 * 2) 1 :=
  grid_cover (by norm_num) (by norm_num) (by norm_num)

theorem cover_origin :
    ∃ j : Fin (gridDepth 1 + 1), (0:ℝ) ≤ gridRadius 3 j.val ∧ gridRadius 3 j.val ≤ max (2 * 0) 3 :=
  grid_cover (by norm_num) (by norm_num) (by norm_num)

theorem just_above_first : (1:ℝ) < 5/4 ∧ 5/4 ≤ gridRadius 1 1 ∧ gridRadius 1 1 < 2 * (5/4) := by
  norm_num [gridRadius]

end Tests.OnlineEnsembleGridCanary
