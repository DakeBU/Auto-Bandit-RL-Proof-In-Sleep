import BanditRLProof.RL.SamplingModes
import BanditRLProof.RL.RealizedRank

/-!
Agarwal et al., June 27, 2026. Definitions 8.1 and 8.2 and Theorem 8.6, pp. 96–100. Infer
the rank statements with integrable residuals from the common budgets and uniform rate.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The same row and column bounds must cover a factorization at every stage. -/
def budgeted {G : Type*} (H d : ℕ) (B C : ℝ) (E : ℕ → G → G → ℝ) : Prop :=
  1 ≤ B ∧ 1 ≤ C ∧
    ∀ h < H, ∃ X W : G → EuclideanSpace ℝ (Fin d), factors (E h) X W B C

theorem budgeted_rank :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (s : S) (H d : ℕ) (B C : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (rate : ℕ → ℝ → ℝ),
    (∀ g, consistent H (q g) (π g)) →
    (budgeted H d B C (modeError false M s H q π) → uniformRate H (scoreFamily M H q) rate →
      qRank M (Measure.dirac s) H d q π) ∧
    ∀ [MeasurableSingletonClass A] [Fintype A],
      budgeted H d B C (modeError true M s H q π) →
      uniformRate H (weightedFamily M H q π) rate → vRank M (Measure.dirac s) H d q π := by
  intro G S A _ _ _ M s H d B C q π rate hc
  obtain ⟨hQ,hV⟩ := sampling_modes M s H q π hc
  constructor
  · intro hb hr
    refine ⟨inferInstance,hc,?_,?_⟩
    · intro h hh i g
      let ν := observationLaw M (Measure.dirac s) h (π i) (π i)
      letI : IsProbabilityMeasure ν := ((hQ h hh).2 i).1
      exact (hr 1 (1/2) Nat.one_pos (by norm_num) (by norm_num) h hh ν).1 g
    · intro h hh
      obtain ⟨X,W,hf⟩ := hb.2.2 h hh
      exact ⟨X,W,B,C,hf⟩
  · intro _ _ hb hr
    refine ⟨inferInstance,hc,?_,?_⟩
    · intro h hh i g
      let ν := explorationLaw M (Measure.dirac s) h (π i)
      letI : IsProbabilityMeasure ν := ((hV h hh).2 i).1
      exact (value_mean M _ H h hh (π i) (π g) (q g) (hc i).1 (hc g)).1.mp
        ((hr 1 (1/2) Nat.one_pos (by norm_num) (by norm_num) h hh ν).1 g)
    · intro h hh
      obtain ⟨X,W,hf⟩ := hb.2.2 h hh
      exact ⟨X,W,B,C,hf⟩

end BanditRLProof.RL.BellmanRank
