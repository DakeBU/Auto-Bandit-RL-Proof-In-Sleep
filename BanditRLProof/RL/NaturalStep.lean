import BanditRLProof.RL.NaturalConsistency

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
The Moore–Penrose direction is the unique shortest exact fit. Express the additive table update with any operator satisfying all four Penrose identities.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def naturalDirection {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (θ : S → A → ℝ) : EuclideanSpace ℝ (S × A) :=
  penroseInverse (logitFisher θ (policyVisits P ρ γ θ))
    (gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ))

def naturalStep {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ) : S → A → ℝ :=
  preconditionedTableStep (logitReturn P ρ γ r)
    (penroseInverse (logitFisher θ (policyVisits P ρ γ θ))) η θ

theorem natural_direction_fit {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) :
    logitFisher θ (policyVisits P ρ γ θ) (naturalDirection P ρ γ r θ) =
      gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ) := by
  exact (penrose_solution _ _ (penrose_inverse_spec _) _ _
    (fisher_consistency P ρ γ hγ hlt r hr θ)).1

theorem natural_direction_minimum {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (θ : S → A → ℝ)
    (w : EuclideanSpace ℝ (S × A))
    (hw : logitFisher θ (policyVisits P ρ γ θ) w = gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ)) :
    ‖naturalDirection P ρ γ r θ‖ ≤ ‖w‖ ∧
      (‖naturalDirection P ρ γ r θ‖ = ‖w‖ ↔ w = naturalDirection P ρ γ r θ) := by
  exact penrose_minimum _ _ (penrose_inverse_spec _) _ w hw

theorem equation_10_7 {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ)
    (L : EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ (S × A))
    (hL : PenrosePair (logitFisher θ (policyVisits P ρ γ θ)) L) :
    tableVector (naturalStep P ρ γ r η θ) =
      tableVector θ + η • L (gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ)) := by
  rw [penrose_unique _ _ _ hL (penrose_inverse_spec _)]
  ext ⟨s,a⟩
  rfl

theorem natural_step_coordinate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    naturalStep P ρ γ r η θ s a = θ s a + η * naturalDirection P ρ γ r θ (s,a) := by
  rfl

end BanditRLProof.PolicyGradient
