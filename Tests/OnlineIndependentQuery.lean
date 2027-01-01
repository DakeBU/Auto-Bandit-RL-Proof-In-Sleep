import BanditRLProof.OnlineIndependentQuery
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineToBatch
open scoped ENNReal

noncomputable section

namespace Tests.OnlineIndependentQueryCanary

def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

def observed (b : Bool) : ℝ := if b then 1 else 0

theorem coin_integral (f : Bool → ℝ) :
    (∫ z, f z ∂coin) = f true / 2 + f false / 2 := by
  haveI (b : Bool) : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
    ⟨by simp⟩
  unfold coin
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [integral_smul_measure, ENNReal.toReal_inv]
  ring

theorem unbiased_before_draw :
    (∫ _ω, ∫ z, (0 - observed z)^2 ∂coin ∂coin) =
      (∫ ω, (0 - observed ω)^2 ∂coin) := by
  have hq := independent_query (P := coin) (ρ := coin) (fun x z => (x - observed z)^2)
    (by
      have hm : Measurable observed := measurable_of_finite _
      exact (measurable_fst.sub (hm.comp measurable_snd)).pow_const 2)
    (fun _ => 0) id measurable_const measurable_id Measure.map_id
    (indepFun_const_left _ _) Integrable.of_finite
  exact hq.2

theorem current_data_leak :
    (∫ ω, (observed ω - observed ω)^2 ∂coin) = 0 ∧
    (∫ ω, ∫ z, (observed ω - observed z)^2 ∂coin ∂coin) = 1/2 := by
  norm_num [coin_integral, observed]

theorem empty_prefix (α : ℕ → ℝ) :
    (∫ ω, ∑ t ∈ range 0, α t * ∫ _ : Bool, observed ω ∂coin ∂coin) =
      ∫ ω, ∑ t ∈ range 0, α t * observed ω ∂coin := by
  exact (equation_3_1 (P := coin) (ρ := coin) (fun x (_ : Bool) => x)
    measurable_fst (fun _ => id) (fun _ => observed) α 0
    (by simp) (by simp) (by simp) (by simp) (by simp)).2.2

theorem signed_weight :
    (∫ z, (-3 : ℝ) * observed z ∂coin) = -(3/2) := by
  norm_num [coin_integral, observed]

end Tests.OnlineIndependentQueryCanary
