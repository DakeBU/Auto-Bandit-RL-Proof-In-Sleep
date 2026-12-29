import BanditRLProof.RL.BudgetedRank
import BanditRLProof.RL.FeasibleChoices

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 100. A one-step zero-reward instance with
one action, candidate and state, and vanishing losses for both samplers.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The one-state one-action deterministic zero-reward model used to test the parameter prescription. -/
def zeroStage : Model Unit Unit :=
  { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
    prob := fun _ => inferInstance
    r := fun _ _ => 0
    meas := fun _ => measurable_const
    bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }

theorem zero_stage_model :
  let q := fun (_ : Unit) (_ : ℕ) (_ : Unit × Unit) => (0:ℝ)
  let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
  (∀ g, consistent 1 (q g) (π g)) ∧ realizes zeroStage 1 (q ()) ∧
    (∀ v, budgeted 1 1 1 1 (modeError v zeroStage () 1 q π)) ∧
    (∀ h < 1, ∀ g z, scoreFamily zeroStage 1 q h g z = 0 ∧
      weightedFamily zeroStage 1 q π h g z = 0) ∧
    ∀ T ε e, followsChoices 1 T ε (fun g => predicted 1 (q g) 0 ()) e (fun _ => ()) := by
  let q := fun (_ : Unit) (_ : ℕ) (_ : Unit × Unit) => (0:ℝ)
  let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
  have hc (g) : consistent 1 (q g) (π g) := ⟨fun _ => measurable_const,
    fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  have hz : realizes zeroStage 1 (q ()) := by
    intro h hh
    rw [Nat.lt_one_iff.mp hh]
    exact ((switch_seed zeroStage 1).2.2 0 Nat.one_pos).symm
  refine ⟨hc,hz,?_,?_,?_⟩
  · intro v
    refine ⟨le_rfl,le_rfl,?_⟩
    intro h hh
    refine ⟨0,0,le_rfl,le_rfl,by simp,by simp,?_⟩
    intro f g
    have he := mode_zero v zeroStage () (q := q) (π := π) (z := ()) (hc ()) hz h hh f
    simpa using he
  · intro h hh g z
    rw [Nat.lt_one_iff.mp hh]
    simp [scoreFamily,weightedFamily,importanceLoss,residual,predicted,zeroStage,Function.uncurry]
  · rintro T ε e t _ ⟨g,hg⟩
    exact ⟨hg,fun _ _ => le_rfl⟩

end BanditRLProof.RL.BellmanRank
