import BanditRLProof.RL.ScalarExperiment
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Construct a measurable deterministic experiment and check the full reward conditions along its trajectories.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def trialState (a l h b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i+1, x => stoppedAdd b (trialState a l h b i x)
      (x*scalarAction a l h b (trialState a l h b i x))

def trialPay (a l h b : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  x*scalarAction a l h b (trialState a l h b i x)

def compatibleLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (K : Kernel ℝ Ω) (a l h b : ℝ) (r : ℕ → Ω → ℝ) (n : ℕ) (m : ℝ) : Prop :=
  ∀ i < n, (∀ᵐ ω ∂(K m), |r i ω| ≤ 1) ∧
    ∃ G : MeasurableSpace Ω, G ≤ mΩ ∧ (∀ t < i, Measurable[G] (r t)) ∧
      ((K m)[r i | G] =ᵐ[K m] fun ω => m*scalarAction a l h b (beforeSum b r i ω))

theorem trial_state_measurable (a l h b : ℝ) (i : ℕ) :
    Measurable (trialState a l h b i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hj := (choice_measurable a l h b).comp ih
    exact Measurable.ite (measurableSet_lt ih.abs measurable_const)
      (ih.add (measurable_id.mul hj)) ih

theorem trial_pay_measurable (a l h b : ℝ) (i : ℕ) :
    Measurable (trialPay a l h b i) := by
  exact measurable_id.mul
    ((choice_measurable a l h b).comp (trial_state_measurable a l h b i))

theorem trial_state_identity (a l h b : ℝ) (i : ℕ) (x : ℝ) :
    beforeSum b (trialPay a l h b) i x = trialState a l h b i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change stoppedAdd b (beforeSum b (trialPay a l h b) i x) (trialPay a l h b i x) = _
    rw [ih]
    rfl

theorem trial_noise_zero (m a l h b : ℝ) (i : ℕ) :
    ∀ᵐ x ∂(Measure.dirac m), trialPay a l h b i x -
      m*scalarAction a l h b (beforeSum b (trialPay a l h b) i x) = 0 := by
  simp [trial_state_identity,trialPay]

theorem trial_compatible (D : Set ℝ) (m a l h b : ℝ) (n : ℕ)
    (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D)
    (valid : ∀ z ∈ D, |m*z| ≤ 1) :
    compatibleLaw (Kernel.deterministic id measurable_id) a l h b (trialPay a l h b) n m := by
  intro i _
  simp only [Kernel.deterministic_apply,id_eq]
  refine ⟨?_,Real.measurableSpace,le_rfl,fun t _ => trial_pay_measurable a l h b t,?_⟩
  · simp only [ae_dirac_eq,Filter.eventually_pure]
    exact valid _ (admissible_choice D a l h b _ ha hl hh)
  · rw [condExp_of_stronglyMeasurable le_rfl
      (trial_pay_measurable a l h b i).stronglyMeasurable (integrable_dirac (by simp))]
    exact (trial_noise_zero m a l h b i).mono fun _ e => sub_eq_zero.mp e

end BanditRLProof.RL.FixedPrior
