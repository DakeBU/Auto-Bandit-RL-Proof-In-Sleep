import BanditRLProof.OnlineValidation
import BanditRLProof.FiniteRealArgmax
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 3.16 and an application of Theorem 3.17, printed pp. 29–32, PDF pp. 41–44.
Definition 3.16 with ordinary real risks and a deterministic proper learner. A uniform success guarantee uses a common algorithm and threshold across distributions.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def excessRisk {D V : Type*} [MeasurableSpace D] (ρ : Measure D) (f : V → D → ℝ) (y : V) : ℝ :=
  population ρ f y - sInf (Set.range (population ρ f))

def realAgnosticPAC {D V : Type*} [MeasurableSpace D] (f : V → D → ℝ) : Prop :=
  (∀ x, Measurable (f x)) ∧
  (∀ (ρ : Measure D) [IsProbabilityMeasure ρ], (∀ x, Integrable (f x) ρ) ∧
    BddBelow (Set.range (population ρ f))) ∧
  ∃ (A : (T : ℕ) → (Fin T → D) → V) (N : ℝ → ℝ → ℕ),
    ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 →
    ∀ (ρ : Measure D) [IsProbabilityMeasure ρ], ∀ T : ℕ, N ε δ ≤ T →
      let E := {z | excessRisk ρ f (A T z) ≤ ε}
      MeasurableSet E ∧ 1 - δ ≤ (Measure.pi (fun _ : Fin T => ρ)).real E

theorem excess_iff {D V : Type*} [MeasurableSpace D] (ρ : Measure D) (f : V → D → ℝ)
    (hb : BddBelow (Set.range (population ρ f))) (y : V) (ε : ℝ) :
    excessRisk ρ f y ≤ ε ↔ ∀ x, population ρ f y ≤ population ρ f x + ε := by
  unfold excessRisk
  constructor
  · intro h x
    have a := csInf_le hb (Set.mem_range_self (f := population ρ f) x)
    linarith
  · intro h
    have a : population ρ f y - ε ≤ sInf (Set.range (population ρ f)) := by
      refine le_csInf ⟨_, Set.mem_range_self y⟩ ?_
      rintro _ ⟨x, rfl⟩
      linarith [h x]
    linarith

theorem risk_well_defined {D V : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x, Integrable (f x) ρ) ∧ BddBelow (Set.range (population ρ f)) := by
  constructor
  · intro x
    apply Integrable.of_bound (hf x).aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hb x z).1]
      exact (hb x z).2
  · refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact integral_nonneg fun z => (hb x z).1

theorem finite_floor {D V : Type*} [MeasurableSpace D] [Fintype V] [Nonempty V]
    (ρ : Measure D) (f : V → D → ℝ) :
    sInf (Set.range (population ρ f)) = univ.inf' univ_nonempty (population ρ f) := by
  let R := population ρ f
  obtain ⟨u, _, e⟩ := (univ : Finset V).exists_mem_eq_inf' univ_nonempty R
  have b (x) : univ.inf' univ_nonempty R ≤ R x := inf'_le R (mem_univ x)
  have h : BddBelow (Set.range R) := by
    refine ⟨univ.inf' univ_nonempty R, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact b x
  refine le_antisymm (e.symm ▸ csInf_le h (Set.mem_range_self u)) ?_
  refine le_csInf ⟨_, Set.mem_range_self u⟩ ?_
  rintro _ ⟨x,rfl⟩
  exact b x

end BanditRL.OnlineRisk
