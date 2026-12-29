import BanditRLProof.RL.ChainStrip

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Divide the normalized sequence by its terminal entry and multiply by the terminal return. Check smoothness and both endpoint equations on an open set.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainExtension (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (i : ℕ) : ℝ :=
  ((H:ℝ)+1) * chainRight H x (H+1) * chainBasis H x i / chainBasis H x (H+1)

theorem chain_basis_positive (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (i : ℕ) (hi : i ≤ H+1) :
    0 < chainBasis H x i := by
  cases i with
  | zero => simp [chainBasis]
  | succ j =>
    obtain ⟨ha,hb⟩ := chain_basis_rise H h x hx j (by omega)
    exact lt_of_lt_of_le zero_lt_one (ha.trans hb)

theorem chain_basis_smooth (H : ℕ) (h : 1 ≤ H) (i : ℕ) (hi : i ≤ H+1) :
    ContDiffOn ℝ ∞ (fun x => chainBasis H x i) (chainStrip H) := by
  induction i using Nat.twoStepInduction with
  | zero => simp only [chainBasis]; exact contDiffOn_const
  | one => simp only [chainBasis]; exact contDiffOn_const
  | more j hj hj1 =>
    have hp := (chain_right_smooth H (j+1)).contDiffOn (s := chainStrip H)
    have hc := chain_discount_positive H h
    simp only [chainBasis]
    exact ((hj1 (by omega) |>.div contDiffOn_const (fun _ _ => hc.ne')).sub
      ((contDiffOn_const.sub hp).mul (hj (by omega)))).div hp
        (fun x hx => (hx (j+1) (by omega)).1.ne')

theorem chain_extension_smooth (H : ℕ) (h : 1 ≤ H) (i : ℕ) (hi : i ≤ H+1) :
    ContDiffOn ℝ ∞ (fun x => chainExtension H x i) (chainStrip H) := by
  exact ((contDiffOn_const.mul (chain_right_smooth H (H+1)).contDiffOn).mul
    (chain_basis_smooth H h i hi)).div (chain_basis_smooth H h (H+1) le_rfl)
       (fun x hx => (chain_basis_positive H h x hx (H+1) le_rfl).ne')

theorem chain_extension_left (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) :
    chainExtension H x 0 = chainDiscount H * chainExtension H x 1 := by
  have hc := chain_discount_positive H h
  have ht := chain_basis_positive H h x hx (H+1) le_rfl
  unfold chainExtension
  rw [chainBasis,chainBasis]
  field_simp

theorem chain_extension_middle (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (j : ℕ) (hj : j < H) :
    chainExtension H x (j+1) =
      chainDiscount H * (chainRight H x (j+1) * chainExtension H x (j+2) +
        (1-chainRight H x (j+1)) * chainExtension H x j) := by
  have hc := chain_discount_positive H h
  have hp := (hx (j+1) (by omega)).1
  have ht := chain_basis_positive H h x hx (H+1) le_rfl
  unfold chainExtension
  rw [chainBasis]
  field_simp
  ring

theorem chain_extension_terminal (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) :
    chainExtension H x (H+1) = ((H:ℝ)+1) * chainRight H x (H+1) := by
  have ht := chain_basis_positive H h x hx (H+1) le_rfl
  unfold chainExtension
  field_simp

end BanditRLProof.PolicyGradient
