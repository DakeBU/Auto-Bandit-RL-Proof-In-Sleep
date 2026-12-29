import BanditRLProof.RL.ConditionalBernstein

/-!
Agarwal et al., June 27, 2026. Correction to Lemma A.7 on p. 190. Subtract the predictable
term in the exponent before integrating.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem adjusted_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X V : Ω → ℝ) (b t c : ℝ) (hx : Measurable X)
    (hv : Measurable V) (ha : ∀ᵐ w ∂P, |X w| ≤ b)
    (hh : ∀ᵐ w ∂P, V w ∈ Icc 0 (b^2)) (u : ℝ) :
    Integrable (fun w => Real.exp (u*(t*X w-c*V w))) P := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (|u| * (|t| * b+|c| * b^2))) ?_
  filter_upwards [ha,hh] with w hw hs
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))

theorem adjusted_step :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (X : Ω → ℝ) (b t : ℝ), Measurable[mΩ] X → Integrable X P →
    (∀ᵐ w ∂P, |X w| ≤ b) → P[X | m] =ᵐ[P] (fun _ => 0) →
    0 ≤ b → 0 ≤ t → t*b < 3 →
    let V := P[fun w => X w ^ 2 | m]
    let c := t^2/(2*(1-t*b/3))
    let Y := fun w => t*X w-c*V w
    (∀ u : ℝ, Integrable (fun w => Real.exp (u*Y w)) P) ∧
      P[fun w => Real.exp (Y w) | m] ≤ᵐ[P] (fun _ => 1) := by
  intro Ω mΩ P _ m hm X b t hx hi ha h0 hb ht hr V c Y
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hV,hc⟩ := conditional_bernstein P m hm X b t hx hi ha h0 hb ht hr
  have hv : Measurable[m] V := stronglyMeasurable_condExp.measurable
  have hj := adjusted_integrable P X V b t c hx (hv.mono hm le_rfl) ha hV
  refine ⟨hj,?_⟩
  let f := fun w => Real.exp (-(c*V w))
  let g := fun w => Real.exp (t*X w)
  have hf : Measurable[m] f := (measurable_const.mul hv).neg.exp
  have hg : Integrable g P := integrable_exp_mul_of_le t b ht hx.aemeasurable
    (ha.mono fun w hw => (le_abs_self _).trans hw)
  have hfg : (fun w => Real.exp (Y w)) = f*g := by
    funext w
    simp only [Y,sub_eq_add_neg,Real.exp_add,Pi.mul_apply,f,g,mul_comm]
  have hk : Integrable (f*g) P := by
    rw [← hfg]
    simpa only [one_mul,Y] using hj 1
  rw [hfg]
  have hu := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hk hg
  filter_upwards [hu,hc] with w hw hw'
  rw [hw,Pi.mul_apply]
  have hz : P[g | m] w ≤ Real.exp (c*V w) :=
    hw'.trans (by rw [add_comm];exact Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

end BanditRLProof.RL.ScalarConcentration
