import BanditRLProof.OnlineBallLeader
open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineSubgradientDescent
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.BallLeaderCanary

theorem zero_clip : radialClip (0:ℝ) = 0 := by
  exact clip_inside _ (by norm_num)

theorem exterior : BanditRL.OnlineGradientDescent.project (ball ℝ) 3 = 1 := by
  rw [ball_projection]
  norm_num [radialClip,Real.norm_eq_abs,min_def]

theorem no_curvature :
    choices (ball ℝ).carrier (ballPenalty (fun _ => 0)) (fun _ _ => 0) 0 =
      (ball ℝ).carrier := by
  ext z
  simp [choices,obj,ballPenalty]

/-- Use the schedules themselves to recover the exact two singleton values. -/
theorem two_dates :
    let g := fun i : ℕ => if i = 0 then (1:ℝ) else 0
    let L := fun j z => (inner ℝ (g j) z : EReal)
    let a := fun j : ℕ => Real.sqrt ((j:ℝ)+1)
    let b := fun j : ℕ => Real.sqrt (max 1 (j:ℝ))
    choices (ball ℝ).carrier (ballPenalty a) L 1 = {-(Real.sqrt 2)⁻¹} ∧
      choices (ball ℝ).carrier (ballPenalty b) L 2 = {-(Real.sqrt 2)⁻¹} := by
  intro g L a b
  constructor
  · refine (ball_calendar g 0).1.trans ?_
    have h : dualState g 1 = -1 := by simp [dualState,g]
    rw [h,Nat.cast_zero,zero_add,sqrt_two_clip.1]
  · refine (ball_calendar g 1).2.1.trans ?_
    have h : dualState g 2 = -1 := by norm_num [dualState,sum_range_succ,g]
    rw [h,Nat.cast_one,one_add_one_eq_two,sqrt_two_clip.1]

end Tests.BallLeaderCanary
