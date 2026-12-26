import BanditRLProof.RL.DiscountedResidualEvent
import Tests.FutureReturn
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.DiscountedResidualEventCanary

open BanditRLProof.PolicyGradient Tests.FutureReturnCanary

def swap : Kernel Bool Bool := Kernel.deterministic Bool.not (measurable_of_countable _)

instance : IsMarkovKernel swap := by unfold swap; infer_instance

theorem step_cost (x : Bool) :
    (∫ y, gain y ∂swap x) = 1 - gain x := by
  rw [swap, Kernel.deterministic_apply, integral_dirac]
  cases x <;> norm_num [gain]

theorem forced :
    fromPoint swap gain (1/2) true = 4/3 ∧ fromPoint swap gain (1/2) false = 2/3 := by
  have h (x : Bool) := point_step swap gain_range
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num) x
  have f := h false
  have g := h true
  rw [show swap false = Measure.dirac true by rw [swap, Kernel.deterministic_apply]; rfl, integral_dirac,
    show gain false = 0 by rfl] at f
  rw [show swap true = Measure.dirac false by rw [swap, Kernel.deterministic_apply]; rfl, integral_dirac,
    show gain true = 1 by rfl] at g
  change fromPoint swap gain (1/2) false = 0 + 1/2 * fromPoint swap gain (1/2) true at f
  change fromPoint swap gain (1/2) true = 1 + 1/2 * fromPoint swap gain (1/2) false at g
  constructor <;> linarith

theorem prefix_true (t : ℕ) :
    MeasurableSet[piLE (X := fun _ : ℕ => Bool) t] {ω : ℕ → Bool | ω t = true} := by
  rw [piLE_eq_comap_frestrictLe]
  let last : ((i : Finset.Iic t) → Bool) → Bool := fun a => a ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have h : Measurable last := measurable_pi_apply _
  exact ⟨last ⁻¹' {true}, h (measurableSet_singleton _), rfl⟩

theorem cannot_repeat (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    (∫ ω in {ω : ℕ → Bool | ω t = true}, gain (ω (t+1)) ∂paths swap μ) = 0 := by
  rw [prefix_transition swap μ gain 1 (fun x => by cases x <;> norm_num [gain]) t _
    (prefix_true t)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro ω hω
  rw [step_cost, show ω t = true from hω]
  norm_num [gain]

theorem no_future_weight (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    (∫ ω, futurePay gain 0 t ω - fromPoint swap gain 0 (ω t) ∂paths swap μ) = 0 := by
  simpa using residual_step swap μ gain 0 gain_range le_rfl zero_lt_one t
    Set.univ MeasurableSet.univ

end Tests.DiscountedResidualEventCanary
