import BanditRLProof.RL.ConditionalReturn
import Tests.FutureReturn
import Tests.DiscountedResidualEvent
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.ConditionalReturnCanary

open BanditRLProof.PolicyGradient Tests.FutureReturnCanary Tests.DiscountedResidualEventCanary

theorem prefix_price (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    (∫ ω in {ω : ℕ → Bool | ω t = true}, futurePay gain (1/2) t ω ∂paths swap μ) =
      (paths swap μ).real {ω : ℕ → Bool | ω t = true} * (4/3) := by
  let D := {ω : ℕ → Bool | ω t = true}
  have m : MeasurableSet D := (piLE (X := fun _ : ℕ => Bool)).le t D (prefix_true t)
  rw [prefix_pay swap μ gain _ gain_range (by norm_num) (by norm_num) t _ (prefix_true t)]
  have h : ∀ ω ∈ D, fromPoint swap gain (1/2) (ω t) = 4/3 := by
    intro ω hω
    rw [show ω t = true from hω, forced.1]
  rw [setIntegral_congr_fun m h, setIntegral_const, smul_eq_mul]

theorem zero_mass :
    (∫ ω in {ω : ℕ → Bool | ω 0 = true}, futurePay gain (1/2) 0 ω
      ∂paths swap (Measure.dirac false)) = 0 := by
  rw [prefix_price]
  have h : (paths swap (Measure.dirac false)) {ω : ℕ → Bool | ω 0 = true} = 0 := by
    have he := congrArg (fun ν : Measure Bool => ν {true})
      (marginal_zero swap (Measure.dirac false))
    simp only [marginal, Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at he
    simpa using he
  simp [Measure.real, h]

theorem history_value (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    (paths swap μ)[futurePay gain (1/2) t | piLE (X := fun _ : ℕ => Bool) t] =ᵐ[paths swap μ]
      fun ω => if ω t then (4/3:ℝ) else 2/3 := by
  have hm : Measurable[piLE (X := fun _ : ℕ => Bool) t] (fun ω : ℕ → Bool => ω t) := by
    rw [piLE_eq_comap_frestrictLe]
    exact (measurable_pi_apply (X := fun _ : Finset.Iic t => Bool)
      ⟨t, Finset.mem_Iic.mpr le_rfl⟩).comp (Measurable.of_comap_le le_rfl)
  filter_upwards [conditional_pay swap μ gain (1/2) gain_range (by norm_num)
    (by norm_num) t _ le_rfl hm] with ω h
  rw [h]
  cases ω t
  · exact forced.2
  · exact forced.1

theorem action_now (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let m := MeasurableSpace.comap (fun ω : ℕ → Bool × Bool => ω t) inferInstance
    ν[futurePay (gain ∘ Prod.snd) 0 t | m] =ᵐ[ν] fun ω => gain (ω t).2 := by
  let r : Bool × Bool → ℝ := gain ∘ Prod.snd
  have hr : ∀ x, r x ∈ Set.Icc 0 1 := fun x => gain_range x.2
  have h (x) : actionValue P π r 0 x = gain x.2 := by
    change fromPoint (transition P π) r 0 x = r x
    rw [point_step _ hr le_rfl zero_lt_one]
    ring
  exact (conditional_action_value P π μ r 0 hr le_rfl zero_lt_one t).trans
    (Eventually.of_forall fun ω => h (ω t))

end Tests.ConditionalReturnCanary
