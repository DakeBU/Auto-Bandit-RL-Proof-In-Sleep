import BanditRLProof.RL.ChainTableAgreement
import Tests.ChainOpenRows
import Tests.LocalDerivativeAgreement
import Mathlib.Tactic

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainTableAgreementCanary

open BanditRLProof.PolicyGradient Tests.ChainOpenRowsCanary Tests.LocalDerivativeAgreementCanary

theorem at_four (g : EuclideanSpace ℝ (Fin 6 × Fin 3) → ℝ)
    (hg : ContDiffAt ℝ ∞ g (b 4)) (he : ∀ y ∈ chainTableSet 4, g y = chainObjective 4 y) :
    iteratedFDeriv ℝ 6 g (b 4) = iteratedFDeriv ℝ 6 (chainObjective 4) (b 4) :=
  chain_table_derivative_unique 4 (by decide) _ (legal 4) g hg (Eventually.of_forall he) 6

theorem all_orders (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (g : EuclideanSpace ℝ (Fin (H+2) × Fin 3) → ℝ) (hg : ContDiffAt ℝ ∞ g (b H))
    (hy : ∀ y ∈ chainTableSet H, ∀ (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π],
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = y (s,i)) → g y = stateValue P π
        (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0)) (m : ℕ) :
    iteratedFDeriv ℝ m g (b H) = iteratedFDeriv ℝ m (chainObjective H) (b H) :=
  chain_return_derivative_unique H h P hP _ (legal H) g hg (Eventually.of_forall hy) m

end Tests.ChainTableAgreementCanary
