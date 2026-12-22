import BanditRLProof.RL.WeightedApproximation

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.WeightedApproximationCanary

theorem missed_action (M : Model Unit Bool) (q : Unit → ℕ → Unit × Bool → ℝ) :
    weightedFamily M 2 q (fun _ _ _ => true) 0 () (((),false),()) = 0 := by
  simp [weightedFamily,importanceLoss,propensityWeight,matchMass]

theorem negative_pair :
    ∃ (M : Model Unit Bool) (q : Unit → ℕ → Unit × Bool → ℝ),
      consistent 2 (q ()) (fun _ _ => true) ∧
      (∀ h < 2, ∀ x, |q () h x| ≤ 2) ∧
      weightedFamily M 2 q (fun _ _ _ => true) 0 () (((),true),()) = -10 := by
  let M : Model Unit Bool :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 1
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨zero_le_one,le_rfl⟩ }
  let q := fun (_ : Unit) (h : ℕ) (_ : Unit × Bool) => if h = 0 then (-2:ℝ) else 2
  have hc : consistent 2 (q ()) (fun _ _ => true) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  refine ⟨M,q,hc,?_,?_⟩
  · intro h _ x
    by_cases he : h = 0 <;> norm_num [q,he]
  · unfold weightedFamily importanceLoss BanditRLProof.RL.BellmanRank.residual
    rw [predicted_greedy hc 1 (by decide)]
    norm_num [propensityWeight,matchMass,q,M]

end Tests.WeightedApproximationCanary
