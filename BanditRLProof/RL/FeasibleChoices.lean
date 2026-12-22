import BanditRLProof.RL.OptimisticValue

/-!
Agarwal et al., June 27, 2026. Algorithm 8 and Lemma 8.15, pp. 99 and 105. If a chosen
radius covers the estimation error, a realization keeps the feasible sets nonempty.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- At every nonempty feasible set the recorded candidate attains the optimistic maximum. -/
def followsChoices {G : Type*} (H T : ℕ) (ε : ℝ) (u : G → ℝ)
    (e : ℕ → ℕ → G → ℝ) (f : ℕ → G) : Prop :=
  ∀ t < T, (survivors H (Real.sqrt T * ε) e t).Nonempty →
    optimistic H (Real.sqrt T * ε) u e t (f t)

theorem feasible_choices :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H T : ℕ) (b ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (f : ℕ → G)
    (e : ℕ → ℕ → G → ℝ) (z : G),
    0 < H → b ≤ ε → (∀ g, consistent H (q g) (π g)) → realizes M H (q z) →
    let E := modeError useV M s H q π
    let u := fun g => predicted H (q g) 0 s
    accurate H T b e E f → followsChoices H T ε u e f →
    accurate H T ε e E f ∧
      ∀ t < T, optimistic H (Real.sqrt T * ε) u e t (f t) := by
  intro G S A _ _ _ v M s H T b ε q π f e z hh hb hc hz E u ha hch
  have ha' : accurate H T ε e E f :=
    fun i hi j hj g => (ha i hi j hj g).trans hb
  have hkeep := (optimistic_value v M s H T ε q π f e z hh hc hz ha').1
  exact ⟨ha',fun t ht => hch t ht ⟨z,hkeep t ht.le⟩⟩

end BanditRLProof.RL.BellmanRank
