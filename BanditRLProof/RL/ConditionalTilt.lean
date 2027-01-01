import BanditRLProof.RL.TiltProduct
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
Agarwal et al., June 27, 2026. Theorem A.5 on p. 190. Integrate a one-step conditional
exponential estimate on an arbitrary probability space.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem tower_multiplier {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (f g : Ω → ℝ) (b : ℝ) (hf : Measurable[m] f) (hp : ∀ w, 0 ≤ f w)
    (hi : Integrable f P) (hj : Integrable g P) (hk : Integrable (f*g) P)
    (hc : P[g | m] ≤ᵐ[P] (fun _ => b)) :
    (∫ w, f w * g w ∂P) ≤ (∫ w, f w ∂P) * b := by
  have he := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hk hj
  rw [← integral_mul_const]
  change (∫ w, (f*g) w ∂P) ≤ _
  rw [← integral_condExp hm]
  apply integral_mono_ae integrable_condExp (hi.mul_const b)
  filter_upwards [he,hc] with w hw hb
  rw [hw,Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left hb (hp w)

theorem conditional_tilt :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (X Y : Ω → ℝ) (t a b : ℝ), Measurable[m] X →
    HasMGFUpperBoundAt X t a P →
    (∀ u : ℝ, Integrable (fun w => Real.exp (u * Y w)) P) →
    P[fun w => Real.exp (t * Y w) | m] ≤ᵐ[P] (fun _ => Real.exp b) →
    HasMGFUpperBoundAt (fun w => X w + Y w) t (a+b) P := by
  intro Ω mΩ P _ m hm X Y t a b hx ha hi he
  letI : MeasurableSpace Ω := mΩ
  have hk := tilt_product P X Y ha.integrable_exp_mul hi
  refine ⟨hk,?_⟩
  let f := fun w => Real.exp (t*X w)
  let g := fun w => Real.exp (t*Y w)
  have hk' : Integrable (f*g) P := by
    simpa only [f,g,Pi.mul_def,mul_add,Real.exp_add] using hk t
  have ht := tower_multiplier P hm f g (Real.exp b)
    (measurable_const.mul hx).exp (fun _ => (Real.exp_pos _).le)
    (ha.integrable_exp_mul t) (hi t) hk' he
  unfold mgf
  simp only [mul_add,Real.exp_add]
  exact ht.trans (mul_le_mul_of_nonneg_right ha.mgf_le (Real.exp_pos _).le)

end BanditRLProof.RL.ScalarConcentration
