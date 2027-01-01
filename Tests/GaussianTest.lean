import BanditRLProof.LowerBounds.GaussianTest
open MeasureTheory ProbabilityTheory
noncomputable section
open BanditRLProof.LowerBounds
namespace Tests.GaussianTestCanary

theorem fair_shift (m : ℝ) :
    affinity volume (gaussianPDFReal m 1) (gaussianPDFReal m 1) = 1 := by
  simpa using unit_affinity m m

theorem separated_means :
    affinity volume (gaussianPDFReal 1 1) (gaussianPDFReal (-1) 1) =
      Real.exp (-(1/2)) := by
  rw [unit_affinity]
  congr 1
  norm_num

theorem event_bound (r t : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    |(gaussianReal r 1).real s - (gaussianReal t 1).real s| ≤ |r-t| / 2 := by
  have he : ∀ x, s.indicator (fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
    intro x
    by_cases h : x ∈ s <;> simp [h]
  simpa only [integral_indicator_const _ hs,smul_eq_mul,mul_one] using
    unit_test r t _ (measurable_const.indicator hs) he

theorem discrete_extremes :
    affinity (Measure.count : Measure (Fin 2)) (fun x => if x = 0 then 1 else 0)
      (fun x => if x = 1 then 1 else 0) = 0 := by
  have he : (fun x : Fin 2 => Real.sqrt
      ((if x = 0 then 1 else 0) * (if x = 1 then 1 else 0))) = fun _ => 0 := by
    funext x
    fin_cases x <;> norm_num
  rw [affinity,he,integral_zero]

end Tests.GaussianTestCanary
