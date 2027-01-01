import BanditRLProof.OnlineCurvedRegret
import Tests.OnlineCurvedStep
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedRegretCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineCurvedStepCanary

def doubled : SupportPolicy (E := ℝ) := fun t _ h _ => 2 * h (Fin.last t)
def stepTwo := curvedStep (fun _ => 2)
def sampleLoss : ℕ → ℝ → EReal := fun _ => sqCost

theorem prefix_legal (T : ℕ) : LegalFeedback board stepTwo sampleLoss 1 doubled T :=
  fun _ _ => sq_support _

theorem second_play : output board stepTwo sampleLoss 1 doubled 1 = 0 := by
  rw [show 1 = 0+1 from rfl,output_succ]
  norm_num [board,BanditRL.OnlineGradientDescent.project_unitInterval,
    stepTwo,curvedStep,selected,doubled,output,history]

theorem first_play_charge : regret board stepTwo sampleLoss 1 doubled 0 1 = 1 := by
  simp [regret,output_zero,sampleLoss,sqCost]

theorem exact_terminal :
    regret board stepTwo sampleLoss 1 doubled 0 1 +
      (∑ _i ∈ range 1, (2:ℝ)) * ‖output board stepTwo sampleLoss 1 doubled 1 - 0‖^2 / 2 ≤
      (∑ t ∈ range 1, ‖selected board stepTwo sampleLoss 1 doubled t‖^2 /
        (∑ _i ∈ range (t+1), (2:ℝ))) / 2 :=
  terminal_regret board (fun _ => 2) sampleLoss 1 doubled 1 ⟨by norm_num,le_rfl⟩
    (fun _ _ => sq_valid) (fun _ _ => by norm_num) (fun _ _ => sq_curvature)
    (prefix_legal 1) 0 ⟨le_rfl,by norm_num⟩

theorem example_bound (T : ℕ) :
    regret board stepTwo sampleLoss 1 doubled 0 T ≤
      (∑ t ∈ range T, ‖selected board stepTwo sampleLoss 1 doubled t‖^2 /
        (∑ _i ∈ range (t+1), (2:ℝ))) / 2 :=
  theorem_4_7 board (fun _ => 2) sampleLoss 1 doubled T ⟨by norm_num,le_rfl⟩
    (fun _ _ => sq_valid) (fun _ _ => by norm_num) (fun _ _ => sq_curvature)
    (prefix_legal T) 0 ⟨le_rfl,by norm_num⟩

theorem no_round : regret board stepTwo sampleLoss 1 doubled 0 0 ≤ 0 := by
  simpa using example_bound 0

end Tests.OnlineCurvedRegretCanary
