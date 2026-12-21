import BanditRLProof.RL.HistoryCoverage
import Mathlib.Probability.Distributions.Uniform
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
open BanditRLProof.DiscountedRL.HistoryCoverage
namespace Tests.HistCoverageCanary

theorem missing_quarter :
    1 / 4 ≤ (visits OfflineFork.transition (Measure.dirac 0) (3/4)
      (fixedRule (fun _ => true))).real {(0,true)} := by
  convert (fork_uncovered (3/4) (by norm_num) (by norm_num)).1 using 1
  norm_num

theorem no_finite :
    ¬ ∃ C : ℝ, covers OfflineFork.transition (Measure.dirac 0) (3/4) OfflineFork.sampleLaw C :=
  (fork_uncovered _ (by norm_num) (by norm_num)).2

theorem uniform_six : covers OfflineFork.transition (Measure.dirac 0) (3/4)
    (PMF.uniformOfFintype (Fin 3 × Bool)).toMeasure 6 := by
  apply covers_of_floor _ _ (by norm_num) (by norm_num) (by norm_num)
  intro x
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num

theorem uniform_square (π : Policy (Fin 3) Bool) (f : Fin 3 × Bool → ℝ) :
    (∫ x, f x ^ 2 ∂visits OfflineFork.transition (Measure.dirac 0) (3/4) π) ≤
      6 * ∫ x, f x ^ 2 ∂(PMF.uniformOfFintype (Fin 3 × Bool)).toMeasure :=
  (square_transfer _ _ _ _ _ (by norm_num) (by norm_num) uniform_six π f Integrable.of_finite).2

end Tests.HistCoverageCanary
