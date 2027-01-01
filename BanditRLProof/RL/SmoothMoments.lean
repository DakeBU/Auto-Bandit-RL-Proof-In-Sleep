import BanditRLProof.RL.AscentMinimum
import BanditRLProof.RL.OracleEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 116–117.
Smoothness gives linear growth of the gradient and a quadratic bound on the absolute Taylor remainder. A square integrable iterate therefore has a square integrable gradient and an integrable objective.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem gradient_second {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    (X : Ω → E) (hx : Measurable X) (hm : MemLp X 2 μ) :
    StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun w => gradient J (X w)) ∧
      MemLp (fun w => gradient J (X w)) 2 μ := by
  have hg : LipschitzWith ⟨β,hb.le⟩ (gradient J) :=
    lipschitzWith_iff_norm_sub_le.mpr hs.2
  have hc := hg.continuous.measurable
  have hx' : Measurable[MeasurableSpace.comap X inferInstance] X :=
    Measurable.of_comap_le le_rfl
  refine ⟨(hc.comp hx').stronglyMeasurable, ?_⟩
  refine ((hm.norm.const_mul β).add (memLp_const ‖gradient J 0‖)).mono'
    (hc.comp hx).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h := hs.2 (X w) 0
  rw [sub_zero] at h
  exact (norm_le_norm_sub_add _ (gradient J 0)).trans (add_le_add_left h _)

theorem smooth_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    (X : Ω → E) (hx : Measurable X) (hm : MemLp X 2 μ) :
    Integrable (fun w => J (X w)) μ := by
  have hp : normLaw (fun z : E => ‖z‖) :=
    ⟨norm_nonneg, fun _ => norm_eq_zero, fun a u => norm_smul a u, norm_add_le⟩
  have hq := ((memLp_two_iff_integrable_sq_norm hm.1).mp hm).const_mul (β / 2)
  have hd := (fderiv ℝ J 0).integrable_comp (hm.integrable (by norm_num))
  have hc : Integrable (fun _ : Ω => J 0) μ := integrable_const _
  have hJ : AEStronglyMeasurable (fun w => J (X w)) μ :=
    (hs.1.continuous.measurable.comp hx).aestronglyMeasurable
  have hi : Integrable (fun w => J (X w) - J 0 - fderiv ℝ J 0 (X w)) μ := by
    refine hq.mono' ((hJ.sub hc.1).sub hd.1) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    simpa only [sub_zero] using smooth_remainder hp ((smooth_equiv hb.le).mp hs)
      0 (X w) (fun _ _ => Set.mem_univ _)
  refine ((hi.add hd).add hc).congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, sub_add_cancel]

end BanditRLProof.PolicyGradient
