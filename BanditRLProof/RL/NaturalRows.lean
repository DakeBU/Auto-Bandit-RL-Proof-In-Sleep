import BanditRLProof.RL.RowTilt

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Solve for the common offset at a visited state. The Moore–Penrose choice sets the direction to zero on unvisited rows.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem natural_direction_supported {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) (hs : 0 < policyVisits P ρ γ θ s) (a : A) :
    naturalDirection P ρ γ r θ (s,a) =
      discountedAdvantage P γ r θ (s,a) + logitRowMean θ (naturalDirection P ρ γ r θ) s := by
  have eq := congrArg (fun x : EuclideanSpace ℝ (S × A) => x (s,a))
    (natural_direction_fit P ρ γ hγ hlt r hr θ)
  dsimp only at eq
  rw [fisher_action, vector_return_coordinate P ρ γ hγ hlt r hr θ] at eq
  exact sub_eq_iff_eq_add.mp
    (mul_left_cancel₀ (mul_pos hs (softmaxProbability_pos (θ s) a)).ne' eq)

theorem natural_direction_unvisited {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (θ : S → A → ℝ)
    (s : S) (hs : policyVisits P ρ γ θ s = 0) (a : A) :
    naturalDirection P ρ γ r θ (s,a) = 0 := by
  let e := EuclideanSpace.single (s,a) (1 : ℝ)
  have hz : logitFisher θ (policyVisits P ρ γ θ) e = 0 := by
    rw [fisher_kernel_iff]
    intro u hu i j
    have h : u ≠ s := fun he => hu (he.symm ▸ hs)
    simp [e, h]
  have q := penrose_kernel _ _ (penrose_inverse_spec _)
    (gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ)) e hz
  change inner ℝ (naturalDirection P ρ γ r θ) (EuclideanSpace.single (s,a) (1 : ℝ)) = 0 at q
  simpa using (EuclideanSpace.inner_single_right (s,a) (1:ℝ)
    (naturalDirection P ρ γ r θ)).symm.trans q

theorem natural_step_unvisited {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ)
    (s : S) (hs : policyVisits P ρ γ θ s = 0) :
    naturalStep P ρ γ r η θ s = θ s ∧
      softmaxProbability (naturalStep P ρ γ r η θ s) = softmaxProbability (θ s) := by
  have he : naturalStep P ρ γ r η θ s = θ s := by
    funext a
    rw [natural_step_coordinate, natural_direction_unvisited P ρ γ r θ s hs,
      mul_zero, add_zero]
  exact ⟨he, congrArg softmaxProbability he⟩

end BanditRLProof.PolicyGradient
