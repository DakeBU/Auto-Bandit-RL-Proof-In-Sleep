import BanditRLProof.RL.UnboundedScores
import BanditRLProof.RL.BoundedResiduals

/-!
Agarwal et al., June 27, 2026. Propositions 8.10 and 8.11, p. 102. Both bounded-rank
implications can fail without a uniform bound across hypotheses.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem unbounded_entries (d : ℕ) (E : ℕ → ℕ → ℝ) (h : ∀ f g, E f g = g) :
    ¬ ∃ (X W : ℕ → EuclideanSpace ℝ (Fin d)) (B C : ℝ), factors E X W B C := by
  rintro ⟨X,W,B,C,hf⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (B*C)
  have he := error_size hf 0 n
  rw [h,abs_of_nonneg (Nat.cast_nonneg n)] at he
  exact hn.not_ge he

theorem occupancy_obstruction :
  let q := fun (g : ℕ) (_ : ℕ) (_ : Unit × Unit) => (g:ℝ)
  let π := fun (_ : ℕ) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  (∀ g, consistent 1 (q g) (π g)) ∧ realizes zeroStage 1 (q 0) ∧
    (∀ h < 1, ∃ β : ℕ → EuclideanSpace ℝ (Fin 1),
      ∃ (ψ : Unit × Unit → EuclideanSpace ℝ (Fin 1)) (χ : Unit → EuclideanSpace ℝ (Fin 1)),
        representsLaw (fun f => pairLaw zeroStage μ (π f) h) β ψ ∧
        representsLaw (fun f => stateLaw zeroStage μ (π f) h) β χ) ∧
    (∀ f g, Integrable (Function.uncurry (residual zeroStage 1 0 (q g)))
      (observationLaw zeroStage μ 0 (π f) (π f)) ∧
      Integrable (Function.uncurry (residual zeroStage 1 0 (q g)))
      (observationLaw zeroStage μ 0 (π f) (π g))) ∧
    ∀ d, ¬ qRank zeroStage μ 1 d q π ∧ ¬ vRank zeroStage μ 1 d q π := by
  let q := fun (g : ℕ) (_ : ℕ) (_ : Unit × Unit) => (g:ℝ)
  let π := fun (_ : ℕ) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  obtain ⟨hc,hz,hu,he⟩ := unbounded_scores
  refine ⟨hc,hz,fun h hh => ⟨fun _ => u,fun _ => u,fun _ => u,hu h hh⟩,?_,?_⟩
  · intro f g
    have hi := (loss_integrable zeroStage 1 0 Nat.one_pos (q g) (π g) g
      (hc g) (by simp [q])).2
    haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
    exact ⟨hi _ (observation_probability zeroStage μ 0 (π f) (π f) (hc f).1 ((hc f).1 0)),
      hi _ (observation_probability zeroStage μ 0 (π f) (π g) (hc f).1 ((hc g).1 0))⟩
  · intro d
    constructor
    · intro h
      exact unbounded_entries d (fun f g => qError zeroStage μ 1 0 (π f) (q g))
        (fun f g => (he f g).1) (h.2.2.2 0 Nat.one_pos)
    · intro h
      exact unbounded_entries d (fun f g => vError zeroStage μ 1 0 (π f) (π g) (q g))
        (fun f g => (he f g).2) (h.2.2.2 0 Nat.one_pos)

end BanditRLProof.RL.BellmanRank
