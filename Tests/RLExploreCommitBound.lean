import BanditRLProof.RL.RLExploreCommitBound
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLExploreCommitBoundCanary

theorem threshold_seventeen : bookRadius 2 (1/2) 17 ≤ 1/2 :=
  (threshold_radius (K := 2) (m := 17) (δ := 1/2) (d := 1)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using threshold_interval.2.le)).2

theorem unique_score {s : Fin 2 → ℝ} (h : ∀ a, |s a - ![(0:ℝ),1] a| < 1/2)
    (b : Fin 2) (hs : s 1 ≤ s b) : b = 1 := by
  apply identify (μ := ![(0:ℝ),1]) (d := 1) (s := s) _ h hs
  intro a ha
  fin_cases a <;> norm_num at *

theorem exploration_only (ω : ArmRewardStream 2) :
    let b := selectedArm (K := 2) (by decide) 17 ω
    exploreCommit 17 34 ω (ETC.actionWithCommit ⟨by decide, 17⟩ b) b :=
  round_robin_path (by decide) 17 34 ω

end Tests.RLExploreCommitBoundCanary
