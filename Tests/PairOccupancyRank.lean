import BanditRLProof.RL.PairOccupancyRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PairOccupancyRankCanary

theorem binary_actions (M : Model Unit Bool)
    (q : ℕ → ℕ → Unit × Bool → ℝ) (π : ℕ → ℕ → Unit → Bool)
    (hc : ∀ g, consistent 1 (q g) (π g)) (hb : ∀ g h, h < 1 → ∀ x, |q g h x| ≤ 2)
    (β : ℕ → EuclideanSpace ℝ (Fin 2)) (ψ : Unit × Bool → EuclideanSpace ℝ (Fin 2))
    (hr : representsLaw (fun f => pairLaw M (Measure.dirac ()) (π f) 0) β ψ) :
    qRank M (Measure.dirac ()) 1 2 q π := by
  refine pair_occupancy_rank M (Measure.dirac ()) 1 2 q π 2 hc hb ?_
  intro h hh
  rw [Nat.lt_one_iff.mp hh]
  exact ⟨β,ψ,hr⟩

theorem no_dates (M : Model Unit Unit) :
    qRank M (Measure.dirac ()) 0 0 (fun _ : Unit => fun _ _ => 0) (fun _ _ _ => ()) :=
  pair_occupancy_rank M _ 0 0 _ _ 0
    (fun _ => ⟨fun _ => measurable_const,by simp⟩) (by simp) (by simp)

end Tests.PairOccupancyRankCanary
