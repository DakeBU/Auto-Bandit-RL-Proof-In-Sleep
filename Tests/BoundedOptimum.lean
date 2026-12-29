import BanditRLProof.RL.BoundedOptimum

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.BoundedOptimumCanary

theorem terminal_zero (M : Model Unit Unit) (H : ℕ)
    (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (T : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hb : boundedBackups M H φ 0 T) : atStage M H H ((),()) = 0 := by
  obtain ⟨_,_,_,hr⟩ := bounded_optimum M H φ 0 T le_rfl hb H le_rfl
  exact le_antisymm (by simpa using (hr ((),())).2) (hr ((),())).1

theorem last_step (M : Model Unit ℕ) (n : ℕ)
    (φ : Unit × ℕ → EuclideanSpace ℝ (Fin 0))
    (T : ℕ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (hb : boundedBackups M (n+1) φ 1 T) (a : ℕ) : atStage M (n+1) n ((),a) ≤ 1 := by
  obtain ⟨_,_,_,hr⟩ := bounded_optimum M (n+1) φ 1 T zero_le_one hb n (Nat.le_succ n)
  simpa using (hr ((),a)).2

end Tests.BoundedOptimumCanary
