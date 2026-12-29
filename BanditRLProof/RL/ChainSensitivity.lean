import BanditRLProof.RL.LocalDerivativeNorm

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
At order zero recover the nonnegative value. At every order the starting norm scales by exactly the discount.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainSensitivity (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (m i : ℕ) : ℝ :=
  ‖iteratedFDeriv ℝ m (fun y => chainExtension H y i) x‖

theorem chain_sensitivity_zero (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H)
    (i : ℕ) (hi : i ≤ H+1) :
    chainSensitivity H x 0 i = chainExtension H x i := by
  unfold chainSensitivity
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  apply abs_of_nonneg
  have hn := chain_basis_positive H h x hx i hi
  have hd := chain_basis_positive H h x hx (H+1) le_rfl
  have hp := (hx (H+1) le_rfl).1
  unfold chainExtension
  positivity

theorem chain_sensitivity_base (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H)
    (hp : ∀ j < H, chainRight H x (j+1) ≤ 1/4) (i : ℕ) (hi : i ≤ H+1) :
    chainSensitivity H x 0 i ≤ (((H:ℝ)+1) / 3^(H+1)) * chainWeight H i := by
  rw [chain_sensitivity_zero H h x hx i hi]
  refine chain_value_profile H (chainRight H x) (chainExtension H x)
    (fun j hj => ⟨(hx (j+1) (by omega)).1.le,hp j hj⟩)
    (chain_extension_left H h x hx) (chain_extension_middle H h x hx) ?_ i hi
  rw [chain_extension_terminal H h x hx]
  exact mul_le_of_le_one_right (by positivity) (hx (H+1) le_rfl).2.le

theorem chain_sensitivity_left (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (m : ℕ) :
    chainSensitivity H x m 0 = chainDiscount H * chainSensitivity H x m 1 := by
  exact local_scale_norm (chain_strip_open H) x hx _ _ _ (chain_discount_range H).1
    (fun y hy => chain_extension_left H h y hy) m

end BanditRLProof.PolicyGradient
