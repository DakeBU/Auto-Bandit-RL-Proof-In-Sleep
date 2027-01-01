import BanditRLProof.RL.LocalDerivativeAgreement
import Tests.ChainOpenRows
import Mathlib.Tactic

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.LocalDerivativeAgreementCanary

open BanditRLProof.PolicyGradient Tests.ChainOpenRowsCanary

theorem one_sided (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ x, 0 < x → g x = x) (m : ℕ) :
    iteratedFDeriv ℝ m g 0 = iteratedFDeriv ℝ m (fun x : ℝ => x) 0 := by
  apply smooth_jet_from_dense_open (S := Set.Ioi (0:ℝ)) isOpen_Ioi (Set.Subset.refl _)
    _ (by simp) g _ hg contDiffAt_id _ m
  exact Filter.Eventually.of_forall he

theorem half_line_value (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ x, 0 < x → g x = x) : g 0 = 0 := by
  have h := one_sided g hg he 0
  simpa using congrArg (fun p => p (fun _ => (0:ℝ))) h

theorem half_line_slope (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ x, 0 < x → g x = x) : ‖iteratedFDeriv ℝ 1 g 0‖ = 1 := by
  rw [one_sided g hg he]
  simp [ContinuousLinearMap.norm_id]

theorem high_order (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ x, 0 < x → g x = x) : ‖iteratedFDeriv ℝ 17 g 0‖ = 0 := by
  rw [one_sided g hg he]
  simpa using affine_iter_higher (ContinuousLinearMap.id ℝ ℝ) 0 0 17 (by decide)

end Tests.LocalDerivativeAgreementCanary
