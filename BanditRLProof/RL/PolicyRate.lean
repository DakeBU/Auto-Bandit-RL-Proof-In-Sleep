import BanditRLProof.RL.ReturnedPolicy
import BanditRLProof.RL.FeasibleChoices
import BanditRLProof.RL.BudgetedRank
import BanditRLProof.RL.ComparatorRate

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Transfer the bound at the comparison
round to every policy minimizing the observed absolute error sum.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- At least one empirical minimizer exists and every minimizing policy has the given gap bound. -/
def recommendedValue {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (s : S) (H T : ℕ) (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A)
    (hc : ∀ g, consistent H (q g) (π g)) (e : ℕ → ℕ → G → ℝ) (f : ℕ → G) (r : ℝ) : Prop :=
  let best := fun t => t < T ∧ ∀ j < T, selfEstimate H e f t ≤ selfEstimate H e f j
  (∃ t, best t) ∧ ∀ t, best t →
    envelope (atStage M H 0) s - returnAt M H (π (f t)) (hc (f t)).1 0 s ≤ r

theorem policy_rate :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H d : ℕ) (B C b ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (f : ℕ → G)
    (e : ℕ → ℕ → G → ℝ) (z : G) (hc : ∀ g, consistent H (q g) (π g)),
    0 < H → 0 < d → 0 < ε → b ≤ ε → realizes M H (q z) → modeRank useV M s H d q π →
    let T := rankRounds H d B C ε
    let E := modeError useV M s H q π
    budgeted H d B C E → accurate H T b e E f →
    followsChoices H T ε (fun g => predicted H (q g) 0 s) e f →
    recommendedValue M s H T q π hc e f
      (9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d B C ε))) := by
  intro G S A _ _ _ v M s H d B C b ε q π f e z hc hh hd he hb hz hr T E hf ha hch
  obtain ⟨ha',ho⟩ := feasible_choices v M s H T b ε q π f e z hh hb hc hz ha hch
  have ht : 0 < T := (rank_rounds H d B C ε hh hd hf.1 hf.2.1 he).1
  obtain ⟨hx,hbest⟩ := returned_policy v M s H T d ε q π f e z hc hh ht hz hr ha' ho
  obtain ⟨j,hj,_,hbd⟩ := comparator_rate H d B C ε e E f hh hd hf.1 hf.2.1 he
    hf.2.2 ha' (fun i hi => (ho i hi).1)
  exact ⟨hx,fun t h => (hbest t h j hj).trans hbd⟩

end BanditRLProof.RL.BellmanRank
