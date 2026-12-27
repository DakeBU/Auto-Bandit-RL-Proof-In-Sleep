import BanditRLProof.RL.AscentLimit
import BanditRLProof.RL.LimitComparison
import BanditRLProof.RL.ZeroAscent
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Factor (10.3) into an exact row step and bound the coefficient by initial mass and total visit mass.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem ascent_scale {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (η : ℝ) (he : 0 ≤ η) (s : S) :
    η * (1-γ)⁻¹ * visits (planMass P γ μ π) s ∈ Set.Icc (η * μ.real {s}) (η * (1-γ)⁻¹) := by
  have hg := sub_pos.mpr hlt
  have h := mul_nonneg he (inv_pos.mpr hg).le
  constructor
  · calc
      η * μ.real {s} = η * (1-γ)⁻¹ * ((1-γ) * μ.real {s}) := by
        rw [mul_assoc η, ← mul_assoc (1-γ)⁻¹, inv_mul_cancel₀ hg.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (visit_lower P π μ γ hγ hlt s) h
  · exact mul_le_of_le_one_right h (visit_interval P π μ γ hγ hlt s).2

theorem ascent_row_entry {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (t : ℕ) (s : S) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := (show ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    z (t+1) s = ascentRow (z t s) (fun a => advantage P r γ (softmaxTable (z t)) (s,a))
      (η * (1-γ)⁻¹ * visits (planMass P γ μ (softmaxTable (z t))) s) := by
  intro z
  funext a
  exact gradient_trajectory_entry P μ γ hγ hlt r hr η θ t s a

end BanditRLProof.PolicyGradient
