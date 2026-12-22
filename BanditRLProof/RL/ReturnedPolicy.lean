import BanditRLProof.RL.SelfPerformance

/-!
Agarwal et al., June 27, 2026. Algorithm 8 and Lemma 8.16, pp. 99, 105 and 107. Compare
the return of every selected policy with any recorded diagonal sum.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem returned_policy :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H T d : ℕ) (ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (f : ℕ → G)
    (e : ℕ → ℕ → G → ℝ) (z : G) (hc : ∀ g, consistent H (q g) (π g)),
    0 < H → 0 < T → realizes M H (q z) → modeRank useV M s H d q π →
    accurate H T ε e (modeError useV M s H q π) f →
    (∀ t < T, optimistic H (Real.sqrt T * ε) (fun g => predicted H (q g) 0 s) e t (f t)) →
    let E := modeError useV M s H q π
    let best := fun t => t < T ∧ ∀ j < T, selfEstimate H e f t ≤ selfEstimate H e f j
    (∃ t, best t) ∧ ∀ t, best t → ∀ j < T,
      envelope (atStage M H 0) s - returnAt M H (π (f t)) (hc (f t)).1 0 s ≤
        diagonalSum H E (f j) + 2*H*ε := by
  intro G S A _ _ _ b M s H T d ε q π f e z hc hH hT hz hr ha ho E best
  obtain ⟨hex,hcomp⟩ := recommended_round H T ε e E f hT
  have hu := (self_performance b M s H T d ε q π f e z hc hH hz hr ha ho).2
  exact ⟨hex,fun t ht j hj => (hu t ht.1).1.trans (hcomp ha t ht j hj)⟩

end BanditRLProof.RL.BellmanRank
