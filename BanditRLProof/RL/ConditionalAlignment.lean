import BanditRLProof.RL.NoiseSquare

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 117.
The current vector is visible at the conditioning level. The random direction is measurable at the ambient level. Pull out the current vector to identify the linear term and split the second moment.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem conditional_alignment {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (hu : μ[g | m] =ᵐ[μ] v) :
    μ[fun w => inner ℝ (v w) (g w) | m] =ᵐ[μ] fun w => ‖v w‖^2 := by
  letI : MeasurableSpace Ω := mΩ
  have hi : Integrable (fun w => inner ℝ (v w) (g w)) μ := by
    exact (hs.norm.integrable_mul hg.norm).mono'
      ((hv.mono hm).aestronglyMeasurable.inner hg.1)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hp := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (innerSL ℝ) hv hi
    (hg.integrable (by norm_num))
  refine hp.trans ?_
  filter_upwards [hu] with w h
  change inner ℝ (v w) (μ[g | m] w) = ‖v w‖^2
  rw [h,real_inner_self_eq_norm_sq]

theorem conditional_second_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (hu : μ[g | m] =ᵐ[μ] v) :
    μ[fun w => ‖g w‖^2 | m] =ᵐ[μ]
      fun w => ‖v w‖^2 + μ[fun u => ‖g u - v u‖^2 | m] w := by
  letI : MeasurableSpace Ω := mΩ
  let G := fun w => ‖g w‖^2
  let V := fun w => ‖v w‖^2
  let C := fun w => inner ℝ (v w) (g w)
  have hG : Integrable G μ := (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  have hV : Integrable V μ := (memLp_two_iff_integrable_sq_norm hs.1).mp hs
  have hC : Integrable C μ :=
    (hs.norm.integrable_mul hg.norm).mono' (hs.1.inner hg.1)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have he : (fun w => ‖g w - v w‖^2) = G + V - (2:ℝ) • C := by
    funext w
    simp only [G,V,C,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,norm_sub_sq_real,
      real_inner_comm (v w) (g w)]
    ring
  have hmV : μ[V | m] = V :=
    condExp_of_stronglyMeasurable hm (hv.norm.pow 2) hV
  rw [he]
  filter_upwards [condExp_sub (hG.add hV) (hC.smul (2:ℝ)) m, condExp_add hG hV m,
    condExp_smul (μ := μ) (2:ℝ) C m, conditional_alignment μ m hm v g hv hs hg hu]
    with w h₁ h₂ h₃ h₄
  change μ[C | m] w = V w at h₄
  change μ[G | m] w = V w + μ[G + V - (2:ℝ) • C | m] w
  rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul, hmV, h₄]
  ring

theorem mean_square_split {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (hu : μ[g | m] =ᵐ[μ] v) :
    (∫ w, ‖g w‖^2 ∂μ) = (∫ w, ‖v w‖^2 ∂μ) + ∫ w, ‖g w - v w‖^2 ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  have hv2 := (memLp_two_iff_integrable_sq_norm hs.1).mp hs
  rw [← integral_condExp hm, integral_congr_ae
    (conditional_second_moment μ m hm v g hv hs hg hu), integral_add hv2 integrable_condExp,
    integral_condExp hm]

end BanditRLProof.PolicyGradient
