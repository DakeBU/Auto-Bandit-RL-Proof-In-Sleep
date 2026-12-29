import BanditRLProof.RL.ChainInterpolation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Recover the actual stationary return from the scalar recurrence whenever a policy supplies the first coordinates. This construction uses an explicit smooth extension.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_scaled_basis (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (V : ℕ → ℝ)
    (hl : V 0 = chainDiscount H * V 1)
    (hi : ∀ j < H, V (j+1) = chainDiscount H *
      (chainRight H x (j+1) * V (j+2) + (1-chainRight H x (j+1)) * V j))
    (i : ℕ) (hu : i ≤ H+1) :
    V i = V 0 * chainBasis H x i := by
  have hc := chain_discount_positive H h
  induction i using Nat.twoStepInduction with
  | zero => simp [chainBasis]
  | one =>
    rw [chainBasis,hl]
    field_simp
  | more j hj hj1 =>
    have hp := (hx (j+1) (by omega)).1
    have he := hi j (by omega)
    rw [hj (by omega), hj1 (by omega)] at he
    rw [chainBasis]
    field_simp
    linarith only [he]

theorem chain_extension_agrees (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π]
    (hm : ∀ i ≤ H+1, (π (chainIndex H i)).real {0} = chainRight H x i)
    (i : ℕ) (hi : i ≤ H+1) :
    chainExtension H x i =
      stateValue P π (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0))
        (chainDiscount H) (chainIndex H i) := by
  let V := fun i => stateValue P π
    (chainPayoff H (fun a => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H i)
  have hq (a : Fin 4) : (if a = 0 then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := by
    split <;> simp
  obtain ⟨hg,hl⟩ := chain_discount_range H
  have hs : ∀ i ≤ H+1, V i = V 0 * chainBasis H x i := by
    apply chain_scaled_basis H h x hx V (chain_initial_step H P hP _ hq _ hg hl π)
    intro j hj
    rw [← hm (j+1) (by omega)]
    exact chain_interior_step H P hP _ hq _ hg hl π j hj
  have he : (1-chainDiscount H) * V (H+1) = chainRight H x (H+1) :=
    (chain_action_stream H P hP _ hg hl π).trans (hm _ le_rfl)
  have ht := chain_basis_positive H h x hx (H+1) le_rfl
  change chainExtension H x i = V i
  rw [chainExtension,← he,hs i hi,hs (H+1) le_rfl]
  field_simp
  linear_combination (V 0 * chainBasis H x i) * chain_discount_cost H

end BanditRLProof.PolicyGradient
