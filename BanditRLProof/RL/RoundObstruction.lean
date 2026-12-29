import BanditRLProof.RL.ImplicitCount
import BanditRLProof.RL.ZeroStageModel
import BanditRLProof.RL.ExactUniformRate

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 100. The supplied rate can be valid for both
loss families and still prevent evaluation of the printed round prescription.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem round_obstruction :
  ∀ c : ℝ, 0 < c →
    let q := fun (_ : Unit) (_ : ℕ) (_ : Unit × Unit) => (0:ℝ)
    let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
    realizes zeroStage 1 (q ()) ∧
    qRank zeroStage (Measure.dirac ()) 1 1 q π ∧
    vRank zeroStage (Measure.dirac ()) 1 1 q π ∧
    (∀ v, budgeted 1 1 1 1 (modeError v zeroStage () 1 q π)) ∧
    (∀ T ε e, followsChoices 1 T ε (fun g => predicted 1 (q g) 0 ()) e (fun _ => ())) ∧
    uniformRate 1 (scoreFamily zeroStage 1 q) (jumpRate c) ∧
    uniformRate 1 (weightedFamily zeroStage 1 q π) (jumpRate c) ∧
    ¬ ∃ T : ℕ, 0 < T ∧
      T = ⌈c * rankLog 1 1 1 1 (jumpRate c 1 ((1/2)/T))⌉₊ := by
  intro c hc
  let q := fun (_ : Unit) (_ : ℕ) (_ : Unit × Unit) => (0:ℝ)
  let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
  obtain ⟨hπ,hz,hb,hl,hch⟩ := zero_stage_model
  have hp (m : ℕ) (_ : m > 0) (p : ℝ) (_ : 0 < p) (_ : p < 1) :=
    ((rate_jump c hc).1 m p).le
  have hQ := exact_uniform_rate 1 (scoreFamily zeroStage 1 q) (jumpRate c)
    (fun h hh g z => (hl h hh g z).1) hp
  have hV := exact_uniform_rate 1 (weightedFamily zeroStage 1 q π) (jumpRate c)
    (fun h hh g z => (hl h hh g z).2) hp
  obtain ⟨hrQ,hrV⟩ := budgeted_rank zeroStage () 1 1 1 1 q π (jumpRate c) hπ
  exact ⟨hz,hrQ (hb false) hQ,hrV (hb true) hV,hb,hch,hQ,hV,implicit_count c hc⟩

end BanditRLProof.RL.BellmanRank
