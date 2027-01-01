import BanditRLProof.RL.NormalizedValueRank
import BanditRLProof.RL.ZeroStageModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. Fixed normalization one does not
force the claimed column bound when scores of either sign are allowed.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem unit_budget_failure :
  let M : Model Unit Unit :=
    { zeroStage with
      r := fun _ _ => 1
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨zero_le_one,le_rfl⟩ }
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let q := fun (g : Bool) (_ : ℕ) (_ : Unit × Unit) => if g then (1:ℝ) else -1
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  normalizedTransitions M 1 (fun _ _ => u) (fun _ _ => u) 1 ∧
    (∀ g, consistent 1 (q g) (π g)) ∧ realizes M 1 (q true) ∧
    (∀ g h, h < 1 → ∀ x, |q g h x| ≤ 1) ∧
    vError M μ 1 0 (π true) (π false) (q false) = -2 ∧
    valueBudgets M μ 1 1 q π 2 ∧
    ∀ d, ¬ ∃ X W : Bool → EuclideanSpace ℝ (Fin d),
      factors (fun f g => vError M μ 1 0 (π f) (π g) (q g)) X W 1 1 := by
  let M : Model Unit Unit :=
    { zeroStage with
      r := fun _ _ => 1
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨zero_le_one,le_rfl⟩ }
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let q := fun (g : Bool) (_ : ℕ) (_ : Unit × Unit) => if g then (1:ℝ) else -1
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  have hu : ⟪u,u⟫ = 1 := by
    change u.ofLp ⬝ᵥ star u.ofLp = 1
    simp [u,dotProduct]
  have hn : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg u]
  have ht : normalizedTransitions M 1 (fun _ _ => u) (fun _ _ => u) 1 := by
    refine ⟨le_rfl,fun _ _ => ⟨measurable_const,fun _ => hn.le,?_,?_⟩⟩
    · intro x s
      rw [hu,show ({s} : Set Unit) = Set.univ from Set.eq_univ_of_forall
        (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)),probReal_univ]
    · intro v c _ hv
      simpa [norm_smul,hn,Real.norm_eq_abs] using hv ()
  have hc (g) : consistent 1 (q g) (π g) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  have hb (g h) (_ : h < 1) (x) : |q g h x| ≤ 1 := by cases g <;> simp [q]
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have he : vError M μ 1 0 (π true) (π false) (q false) = -2 := by
    norm_num [vError,stateLaw,stepMean,residual,predicted,q,M]
  refine ⟨ht,hc,?_,hb,he,?_,?_⟩
  · intro h hh
    rw [Nat.lt_one_iff.mp hh]
    simpa [M,q] using ((switch_seed M 1).2.2 0 Nat.one_pos).symm
  · rw [show (2:ℝ) = 1*2 by norm_num]
    refine normalized_value_rank M μ 1 (fun _ _ => u) (fun _ _ => u) 1 q π 2 ht hc
      (by simpa using hb) (by norm_num) ?_
    intro g h hh s
    rw [Nat.lt_one_iff.mp hh]
    cases g <;> norm_num [stepMean,residual,predicted,q,M]
  · rintro d ⟨X,W,hf⟩
    have h := error_size hf true false
    rw [he] at h
    norm_num at h

end BanditRLProof.RL.BellmanRank
