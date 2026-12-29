import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 117.
Use the nonnegative conditional second moment of the noise. A finite uniform bound first proves square integrability and then controls the ordinary conditional and unconditional moments.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace BanditRLProof.PolicyGradient

def noiseBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (e : Ω → E) (σ : ℝ) : Prop :=
  μ⁻[fun w => ENNReal.ofReal (‖e w‖^2) | m] ≤ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)

theorem noise_square {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (e : Ω → E) (he : AEStronglyMeasurable[mΩ] e μ)
    (σ : ℝ) (hb : noiseBound (mΩ := mΩ) μ m e σ) :
    MemLp e 2 μ ∧ μ[fun w => ‖e w‖^2 | m] ≤ᵐ[μ] fun _ => σ^2 := by
  letI : MeasurableSpace Ω := mΩ
  let f := fun w => ENNReal.ofReal (‖e w‖^2)
  have hf : AEMeasurable f μ := (he.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hfin : (∫⁻ w, f w ∂μ) ≠ ∞ := by
    rw [← lintegral_condLExp hm μ f]
    refine ne_of_lt ((lintegral_mono_ae hb).trans_lt ?_)
    simp
  have heq : (fun w => (f w).toReal) = fun w => ‖e w‖^2 :=
    funext fun w => ENNReal.toReal_ofReal (sq_nonneg _)
  have hi := (integrable_toReal_iff hf
    (Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))).mpr hfin
  have hc := toReal_condLExp m hf hfin
  rw [heq] at hi hc
  refine ⟨(memLp_two_iff_integrable_sq_norm he).mpr hi, ?_⟩
  filter_upwards [hc,hb] with w hw h
  rw [← hw]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

theorem noise_energy {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (e : Ω → E) (he : AEStronglyMeasurable[mΩ] e μ)
    (σ : ℝ) (hb : noiseBound (mΩ := mΩ) μ m e σ) :
    (∫ w, ‖e w‖^2 ∂μ) ≤ σ^2 := by
  letI : MeasurableSpace Ω := mΩ
  have h := (noise_square μ m hm e he σ hb).2
  rw [← integral_condExp hm]
  exact (integral_mono_ae integrable_condExp (integrable_const _) h).trans_eq (by simp)

end BanditRLProof.PolicyGradient
