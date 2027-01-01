import BanditRLProof.RL.ChainTable

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Establish local smoothness, the conditional derivative bound and the unconditional value shortfall for the same feasible parameter table.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_objective_local (H : ℕ) (h : 1 ≤ H)
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) :
    ContDiffAt ℝ ∞ (chainObjective H) x := by
  exact (chain_extension_smooth H h 0 (by omega)).contDiffAt
    ((chain_strip_open H).mem_nhds (chain_table_strip H hx))

theorem chain_table_small (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hf : ∀ s, x (s,0) < 1/4) (j : ℕ) :
    chainRight H x (j+1) ≤ 1/4 := by
  exact (hf (chainIndex H (j+1))).le

theorem chain_objective_decay (H : ℕ) (h : 1 ≤ H)
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) (hf : ∀ s, x (s,0) < 1/4)
    (k : ℕ) (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    ‖iteratedFDeriv ℝ k (chainObjective H) x‖ ≤ (1/3:ℝ)^((H:ℝ)/4) := by
  exact (chain_derivative_start H h x (chain_table_strip H hx)
    (fun j _ => chain_table_small H x hf j) k).trans (chain_threshold_decay H h k hk)

theorem chain_objective_shortfall (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) (hf : ∀ s, x (s,0) < 1/4) :
    ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2 / 3^H ≤ topV P
      (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0) -
      chainObjective H x := by
  obtain ⟨π,hπ,hm⟩ := chain_table_realized H x hx
  rw [chain_table_return H h P hP x hx π hm]
  exact (chain_value_clause H h P hP (fun s i => x (s,i)) hx.1 hx.2 hf).2 π hm

end BanditRLProof.PolicyGradient
