import BanditRLProof.RL.ChainObstruction

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Combine policy existence, equality with the smooth objective, operator norm decay for every eligible order and a performance gap for every matching stationary policy.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_policy_obstruction (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) (hf : ∀ s, x (s,0) < 1/4) :
    (∃ π : Kernel (Fin (H+2)) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = x (s,i)) ∧
    ContDiffAt ℝ ∞ (chainObjective H) x ∧
    (∀ k : ℕ, (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1 →
      ‖iteratedFDeriv ℝ k (chainObjective H) x‖ ≤ (1/3:ℝ)^((H:ℝ)/4)) ∧
    (∀ (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π],
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = x (s,i)) →
      chainObjective H x = stateValue P π
        (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0) ∧
      ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2 / 3^H ≤
        topV P (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0) -
        stateValue P π (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0)) := by
  refine ⟨chain_table_realized H x hx,chain_objective_local H h x hx,
    chain_objective_decay H h x hx hf,?_⟩
  intro π hπ hm
  have he := chain_table_return H h P hP x hx π hm
  refine ⟨he,?_⟩
  rw [← he]
  exact chain_objective_shortfall H h P hP x hx hf

end BanditRLProof.PolicyGradient
