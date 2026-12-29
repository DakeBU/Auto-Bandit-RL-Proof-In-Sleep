import BanditRLProof.OnlineChargeBall

namespace Tests.OnlineChargeBallCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

theorem scaled_norm : normLaw (fun x : ℝ => 2 * ‖x‖) := by
  refine ⟨fun x => by positivity, fun x => by simp, ?_, ?_⟩
  · intro r x
    change 2 * ‖r • x‖ = |r| * (2 * ‖x‖)
    rw [norm_smul, Real.norm_eq_abs]
    ring
  · intro x y
    linarith [norm_add_le x y]

theorem scaled_dual : dualSize (fun x : ℝ => 2 * ‖x‖) 6 = 3 := by
  obtain ⟨⟨u, hu, e⟩, _, hi⟩ := dual_bounds scaled_norm 6
  have h := hi (1/2)
  have ih (y : ℝ) : inner ℝ (6:ℝ) y = 6 * y := RCLike.inner_apply' (6:ℝ) y
  rw [ih] at h e
  rw [show 2 * ‖(1:ℝ) / 2‖ = 1 by norm_num, mul_one] at h
  norm_num at h
  rw [Real.norm_eq_abs] at hu
  apply le_antisymm
  · linarith [le_abs_self u]
  · exact h

theorem scaled_point (v : ℝ) (h : 2 * ‖v‖ ≤ 1 / 2) :
    inner ℝ (6:ℝ) v - 2 / 2 * (2 * ‖v‖) ^ 2 ≤ 5 / 4 := by
  have q := charge_ball_le scaled_norm 6 2 1 (by norm_num) v h
  rw [scaled_dual] at q
  norm_num [max_def] at q ⊢
  exact q

theorem attained_cap :
    IsGreatest ((fun v : ℝ => inner ℝ (6:ℝ) v - 2 / 2 * (2 * ‖v‖) ^ 2) ''
      {v | 2 * ‖v‖ ≤ 1 / 2}) (5 / 4) := by
  have q := charge_ball_greatest scaled_norm 6 2 1 (by norm_num) (by norm_num)
  rw [scaled_dual] at q
  norm_num [max_def] at q ⊢
  exact q

theorem only_zero (g : ℝ) :
    ((fun v : ℝ => inner ℝ g v - (-1) / 2 * (2 * ‖v‖) ^ 2) '' {v | 2 * ‖v‖ ≤ 0}) = {0} :=
  charge_zero_ball scaled_norm g (-1)

end Tests.OnlineChargeBallCanary
