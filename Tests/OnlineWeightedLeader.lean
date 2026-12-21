import BanditRLProof.OnlineWeightedLeader
open Set Finset BanditRL.OnlineGamma BanditRL.OnlineLearning.Leader
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.WeightedLeaderCanary

theorem gain_sparse :
    let x := fun _ : Fin 2 => (1:ℝ)/2
    let g := fun i : Fin 2 => if i = 0 then (1:ℝ) else 0
    (∑ i, g i ^ 2 * x i) = 1/2 ∧ (∑ i, g i ^ 2 * x i) < ‖g‖^2 := by
  intro x g
  have h : 1 ≤ ‖g‖ := by simpa [g] using norm_le_pi_norm g 0
  have he : (∑ i, g i ^ 2 * x i) = 1/2 := by norm_num [x,g,Fin.sum_univ_two]
  exact ⟨he,by nlinarith⟩

theorem not_normalized :
    (∑ i, rawTilt (fun _ : Fin 2 => 1/2) (fun _ => Real.log 2) 1 i) = 1/2 := by
  norm_num [rawTilt,Fin.sum_univ_two,Real.exp_neg,Real.exp_log]

theorem negative_grows :
    rawTilt (fun _ : Fin 1 => 1) (fun _ => -Real.log 2) 1 0 = 2 := by
  norm_num [rawTilt,Real.exp_log]

theorem zero_fixed {d : ℕ} (x : Fin d → ℝ) (a : ℝ) :
    rawTilt x (fun _ => 0) a = x := by
  funext i
  simp [rawTilt]

end Tests.WeightedLeaderCanary
