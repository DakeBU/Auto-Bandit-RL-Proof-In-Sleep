import BanditRLProof.RL.CircleMixed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Put the uniform product law on the angle parameters.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def circleLaw : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2*Real.pi))

def angularPrior (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => circleLaw)

theorem circle_law_probability : IsProbabilityMeasure circleLaw := by
  constructor
  unfold circleLaw
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

theorem circle_law_closed : circleLaw (Set.Icc 0 (2*Real.pi)) = 1 := by
  unfold circleLaw
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Icc_self, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

theorem circle_law_integral (f : ℝ → ℝ) :
    (∫ z, f z ∂circleLaw) = (2*Real.pi)⁻¹ * ∫ z in (0:ℝ)..2*Real.pi, f z := by
  unfold circleLaw
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]

theorem angular_probability (m : ℕ) : IsProbabilityMeasure (angularPrior m) := by
  letI : IsProbabilityMeasure circleLaw := circle_law_probability
  unfold angularPrior
  infer_instance

theorem angular_box_ae (m : ℕ) :
    ∀ᵐ θ ∂angularPrior m, θ ∈ Set.univ.pi (fun _ => Set.Icc 0 (2*Real.pi)) := by
  letI : IsProbabilityMeasure circleLaw := circle_law_probability
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
  unfold angularPrior
  rw [Measure.pi_pi]
  simp [circle_law_closed]

theorem angular_integrable {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (angularPrior m) := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  have comp : IsCompact (Set.univ.pi (fun _ : Fin m => Set.Icc (0:ℝ) (2*Real.pi))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hi : IntegrableOn f (Set.univ.pi (fun _ : Fin m => Set.Icc (0:ℝ) (2*Real.pi)))
      (angularPrior m) := hf.continuousOn.integrableOn_compact comp
  unfold IntegrableOn at hi
  rw [Measure.restrict_eq_self_of_ae_mem (angular_box_ae m)] at hi
  exact hi

end BanditRLProof.RL.AngularLower
