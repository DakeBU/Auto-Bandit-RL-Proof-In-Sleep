import BanditRLProof.RL.BernsteinMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
Agarwal et al., June 27, 2026. Correction to Lemma A.7 on p. 190. Bound the conditional
moment by a linear function of the conditional second moment.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem conditional_square {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (X : Ω → ℝ) (b : ℝ) (hx : Measurable[mΩ] X) (ha : ∀ᵐ w ∂P, |X w| ≤ b) :
    ∀ᵐ w ∂P, P[fun a => X a ^ 2 | m] w ∈ Icc 0 (b^2) := by
  letI : MeasurableSpace Ω := mΩ
  have h : Integrable (fun w => X w ^ 2) P :=
    (bounded_square P _ b hx.aemeasurable ha).integrable_sq
  have hlo : (fun _ => (0:ℝ)) ≤ᵐ[P] (fun w => X w ^ 2) :=
    Filter.Eventually.of_forall fun w => sq_nonneg _
  have hhi : (fun w => X w ^ 2) ≤ᵐ[P] (fun _ => b^2) := by
    filter_upwards [ha] with w hw
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have l := condExp_mono (m := m) (integrable_const _) h hlo
  have u := condExp_mono (m := m) h (integrable_const _) hhi
  rw [condExp_const hm] at l u
  filter_upwards [l,u] with w hl hu
  exact ⟨hl,hu⟩

theorem conditional_bernstein :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (X : Ω → ℝ) (b t : ℝ), Measurable[mΩ] X → Integrable X P →
    (∀ᵐ w ∂P, |X w| ≤ b) → P[X | m] =ᵐ[P] (fun _ => 0) →
    0 ≤ b → 0 ≤ t → t*b < 3 →
    let V := P[fun w => X w ^ 2 | m]
    let c := t^2/(2*(1-t*b/3))
    (∀ᵐ w ∂P, V w ∈ Icc 0 (b^2)) ∧
      P[fun w => Real.exp (t*X w) | m] ≤ᵐ[P] (fun w => 1+c*V w) := by
  intro Ω mΩ P _ m hm X b t hx hi ha h0 _ ht hr V c
  letI : MeasurableSpace Ω := mΩ
  refine ⟨conditional_square P hm X b hx ha,?_⟩
  let Q := fun w => X w ^ 2
  have hQ : Integrable Q P := (bounded_square P _ b hx.aemeasurable ha).integrable_sq
  have hj := integrable_exp_mul_of_le t b ht hx.aemeasurable
    (ha.mono fun w hw => (le_abs_self _).trans hw)
  have hu := (integrable_const (1:ℝ) (μ := P)).add (hi.smul t)
  have hk := hQ.smul c
  have h : (fun w => Real.exp (t*X w)) ≤ᵐ[P] (fun _ => (1:ℝ)) + t • X + c • Q := by
    filter_upwards [ha] with w hw
    have hh : |t*X w| ≤ t*b := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hw ht
    refine (third_remainder _ _ hh hr).trans ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,c,Q]
    exact le_of_eq (by ring)
  have hd := condExp_mono (m := m) hj (hu.add hk) h
  filter_upwards [hd,condExp_add hu hk m,condExp_add (integrable_const (1:ℝ) (μ := P))
    (hi.smul t) m,condExp_smul t X m (μ := P),condExp_smul c Q m (μ := P),h0]
    with w hw h1 h2 h3 h4 hz
  simp only [h1,Pi.add_apply,h2,h3,h4,condExp_const hm,Pi.smul_apply,smul_eq_mul,hz,
    mul_zero,add_zero] at hw
  exact hw

end BanditRLProof.RL.ScalarConcentration
