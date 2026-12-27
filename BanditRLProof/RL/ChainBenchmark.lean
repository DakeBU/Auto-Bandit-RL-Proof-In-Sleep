import BanditRLProof.RL.ChainCandidate

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use an attainable comparison return to bound the history-dependent optimum and subtract the candidate estimate.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_optimum_bound (H : ℕ) (h : 1 ≤ H) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1) (hone : q 0 = 1) :
    ((H:ℝ)+1)/8 ≤ topV P (chainPayoff H q) (chainDiscount H) (chainIndex H 0) := by
  obtain ⟨D,hd,ht,hj⟩ := chain_right_comparator H P hP q hq _
    (chain_discount_range H).1 (chain_discount_range H).2 hone
  rw [chain_horizon_cost] at ht
  exact (chain_forward_lower H h D hd ht).trans hj

theorem chain_stationary_gap (H : ℕ) (h : 1 ≤ H) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1) (hone : q 0 = 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < H, (π (chainIndex H (j+1))).real {0} ≤ 1/4) :
    ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2 / 3^H ≤
      topV P (chainPayoff H q) (chainDiscount H) (chainIndex H 0) - stateValue P π (chainPayoff H q) (chainDiscount H) (chainIndex H 0) := by
  exact sub_le_sub (chain_optimum_bound H h P hP q hq hone)
    (chain_candidate_bound H P hP q hq π hp)

end BanditRLProof.PolicyGradient
