import BanditRLProof.RL.ChainTableAgreement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Transfer the decay estimate to any smooth representative matching the nearby feasible returns. Test the full eligible range at H equal to 4097.
-/

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_return_derivative_decay (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) (hf : ∀ s, x (s,0) < 1/4)
    (g : EuclideanSpace ℝ (Fin (H+2) × Fin 3) → ℝ) (hg : ContDiffAt ℝ ∞ g x)
    (hy : ∀ᶠ y in 𝓝 x, y ∈ chainTableSet H → ∀ (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π],
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = y (s,i)) → g y = stateValue P π
        (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0))
    (k : ℕ) (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ (1/3:ℝ)^((H:ℝ)/4) := by
  rw [chain_return_derivative_unique H h P hP x hx g hg hy k]
  exact chain_objective_decay H h x hx hf k hk

end BanditRLProof.PolicyGradient
