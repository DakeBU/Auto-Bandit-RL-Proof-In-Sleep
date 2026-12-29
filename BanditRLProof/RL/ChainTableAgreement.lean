import BanditRLProof.RL.LocalDerivativeAgreement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Identify all finite derivatives of the chain objective using nearby agreement on feasible rows or the actual stationary return.
-/

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_table_derivative_unique (H : ℕ) (h : 1 ≤ H)
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H)
    (g : EuclideanSpace ℝ (Fin (H+2) × Fin 3) → ℝ) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ chainTableSet H → g y = chainObjective H y) (m : ℕ) :
    iteratedFDeriv ℝ m g x = iteratedFDeriv ℝ m (chainObjective H) x := by
  exact smooth_jet_from_dense_open (chain_open_rows_open H) (chain_open_rows_subset H)
    x (chain_rows_closure H x hx) g (chainObjective H) hg (chain_objective_local H h x hx) he m

theorem chain_return_derivative_unique (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H)
    (g : EuclideanSpace ℝ (Fin (H+2) × Fin 3) → ℝ) (hg : ContDiffAt ℝ ∞ g x)
    (hy : ∀ᶠ y in 𝓝 x, y ∈ chainTableSet H → ∀ (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π],
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = y (s,i)) → g y = stateValue P π
        (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0)) (m : ℕ) :
    iteratedFDeriv ℝ m g x = iteratedFDeriv ℝ m (chainObjective H) x := by
  apply chain_table_derivative_unique H h x hx g hg _ m
  filter_upwards [hy] with y he
  intro hrow
  obtain ⟨π,hπ,hm⟩ := chain_table_realized H y hrow
  exact (he hrow π hm).trans (chain_table_return H h P hP y hrow π hm).symm

end BanditRLProof.PolicyGradient
