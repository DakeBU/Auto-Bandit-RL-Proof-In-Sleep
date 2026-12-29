import BanditRLProof.RL.FixedPriorAverage
import Tests.StoppedObservation
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.FixedPriorAverageCanary

open BanditRLProof.RL.FixedPrior Tests.StoppedObservationCanary

theorem empty_charge (x : ℝ) : errorCharge 0 x = 0 := by
  simp [errorCharge]

theorem unit_scale : errorCharge 10000 1 = 10000*Real.exp (-1) := by
  norm_num [errorCharge]

theorem moving_input (k : ℕ) (hk : 0 < k) :
    errorCharge k (1/(k:ℝ)) = Real.exp (-((1:ℝ)/10000)) := by
  have hp : (k:ℝ) ≠ 0 := by positivity
  unfold errorCharge
  rw [mul_one_div_cancel hp,one_mul]

theorem empty_regret (k : ℕ) :
    (0:ℝ) ≤ 2*((k:ℝ)/10000+1) + 2*k*errorCharge k 0 := by
  exact risk_envelope k 0 0 1 0 le_rfl (by simp; positivity) (by simp) (by simp)

theorem small_error (k : ℕ) :
    ‖errorCharge k (1/2)‖ ≤ 10000 :=
  charge_uniform k (1/2) (by norm_num)

theorem zero_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ => ∫ _ω, errorCharge k 0 ∂μ) atTop (𝓝 0) :=
  fixed_prior_decay μ (fun _ => 0) measurable_const (fun _ => le_rfl)

theorem constant_example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧ (∫ _ω, (2:ℝ) ∂μ) < Real.sqrt ((k:ℝ)^2)/2500 := by
  apply below_square_target μ (fun _ => 0) measurable_const (fun _ => le_rfl)
    (fun _ _ => 2) (fun _ => integrable_const _)
  intro k _
  exact Eventually.of_forall fun _ => by rw [charge_zero]; linarith [Nat.cast_nonneg (α := ℝ) k]

end Tests.FixedPriorAverageCanary
