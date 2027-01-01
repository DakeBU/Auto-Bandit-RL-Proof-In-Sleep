import BanditRLProof.OnlineMirrorLeader
open Set Finset BanditRL.OnlineBregman
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.MirrorLeaderCanary

theorem mixed_feedback :
    choices Set.univ (ballPenalty (fun _ => (1/2 : ℝ)⁻¹))
      (fun j z => (inner ℝ (if j = 0 then (2:ℝ) else -1) z : EReal)) 2 =
      {(-1/2 : ℝ)} := by
  rw [quadratic_leaders (by norm_num : 0 < (1/2 : ℝ))
    (fun j => if j = 0 then (2:ℝ) else -1)]
  norm_num [dualState,Finset.sum_range_succ,smul_eq_mul]

theorem no_move (x η : ℝ) :
    mirrorChoices (fun z : ℝ => ‖z‖^2 / 2) η 0 x = {x} := by
  rw [mirror_single,smul_zero,sub_zero]

theorem flat_ties :
    mirrorPath (fun _ : ℝ => 0) 1 (fun _ => 0) (fun _ => 0) 2 ∧
    play Set.univ (fun _ (_ : ℝ) => 0) (fun _ _ => 0) (fun _ => 1) 3 ∧
    (0:ℝ) ≠ 1 := by
  simp [mirrorPath,mirrorChoices,isMinOn_iff,divergence,play,choices,obj]

theorem impossible_start :
    ¬ mirrorPath (fun z : ℝ => z) 1 (fun _ => 0) (fun _ => 0) 0 := by
  intro h
  have hh := isMinOn_iff.mp h.1 (-1) (Set.mem_univ _)
  norm_num at hh

end Tests.MirrorLeaderCanary
