import BanditRLProof.RL.OccupancyCoordinates
import BanditRLProof.RL.ZeroStageModel

/-!
Agarwal et al., June 27, 2026. Propositions 8.10 and 8.11, p. 102. A realizable family
with scalar occupancies and unbounded mean errors in both modes.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem unbounded_scores :
  let q := fun (g : ℕ) (_ : ℕ) (_ : Unit × Unit) => (g:ℝ)
  let π := fun (_ : ℕ) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  (∀ g, consistent 1 (q g) (π g)) ∧ realizes zeroStage 1 (q 0) ∧
    (∀ h < 1, representsLaw (fun f => pairLaw zeroStage μ (π f) h)
      (fun _ => u) (fun _ => u) ∧
      representsLaw (fun f => stateLaw zeroStage μ (π f) h) (fun _ => u) (fun _ => u)) ∧
    ∀ f g, qError zeroStage μ 1 0 (π f) (q g) = g ∧
      vError zeroStage μ 1 0 (π f) (π g) (q g) = g := by
  let q := fun (g : ℕ) (_ : ℕ) (_ : Unit × Unit) => (g:ℝ)
  let π := fun (_ : ℕ) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hu : ⟪u,u⟫ = 1 := by
    change u.ofLp ⬝ᵥ star u.ofLp = 1
    simp [u,dotProduct]
  have hc (g) : consistent 1 (q g) (π g) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  have hs (f : ℕ) (h : ℕ) := occupancy_laws zeroStage μ _ (hc f).1 h
  refine ⟨hc,?_,?_,?_⟩
  · intro h hh
    rw [Nat.lt_one_iff.mp hh]
    simpa [zeroStage] using ((switch_seed zeroStage 1).2.2 0 Nat.one_pos).symm
  · intro h _
    constructor
    · intro f x
      haveI := (hs f h).2.1
      have hx : ({x} : Set (Unit × Unit)) = Set.univ := Set.eq_univ_of_forall
        fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
      change (pairLaw zeroStage μ (π f) h).real {x} = ⟪u,u⟫
      rw [hx,probReal_univ,hu]
    · intro f x
      haveI := (hs f h).1
      have hx : ({x} : Set Unit) = Set.univ := Set.eq_univ_of_forall
        fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
      change (stateLaw zeroStage μ (π f) h).real {x} = ⟪u,u⟫
      rw [hx,probReal_univ,hu]
  · intro f g
    haveI := (hs f 0).1
    haveI := (hs f 0).2.1
    have he (x : Unit × Unit) : stepMean zeroStage 1 0 (q g) x = g := by
      simp [q,stepMean,residual,predicted,zeroStage]
    change qError zeroStage μ 1 0 (π f) (q g) = g ∧
      vError zeroStage μ 1 0 (π f) (π g) (q g) = g
    simp [qError,vError,he]

end BanditRLProof.RL.BellmanRank
