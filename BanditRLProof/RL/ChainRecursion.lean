import BanditRLProof.RL.ChainSensitivity

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Control the terminal and interior norms. A derivative on one of the affine weights leaves the neighboring continuation at the preceding order.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_sensitivity_terminal (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (n : ℕ) :
    chainSensitivity H x (n+1) (H+1) ≤ (H:ℝ)+1 := by
  unfold chainSensitivity
  rw [local_scale_norm (chain_strip_open H) x hx _ (fun y => chainRight H y (H+1))
    ((H:ℝ)+1) (by positivity) (fun y hy => chain_extension_terminal H h y hy)]
  apply mul_le_of_le_one_right (by positivity)
  have he := affine_iter_budget
    (EuclideanSpace.proj (chainIndex H (H+1),0) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) →L[ℝ] ℝ)
    0 (coordinate_iter_bound _) x n
  simp only [zero_add] at he
  exact he

theorem chain_sensitivity_vanish (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (m : ℕ) (hm : 2 ≤ m) :
    chainSensitivity H x m (H+1) = 0 := by
  unfold chainSensitivity
  rw [local_scale_norm (chain_strip_open H) x hx _ (fun y => chainRight H y (H+1))
    ((H:ℝ)+1) (by positivity) (fun y hy => chain_extension_terminal H h y hy)]
  have he := affine_iter_higher
    (EuclideanSpace.proj (chainIndex H (H+1),0) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) →L[ℝ] ℝ)
    0 x m hm
  simp only [zero_add] at he
  exact (congrArg (((H:ℝ)+1)*·) he).trans (mul_zero _)

theorem chain_sensitivity_middle (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H)
    (n j : ℕ) (hj : j < H) :
    chainSensitivity H x (n+1) (j+1) ≤
      chainDiscount H * (chainRight H x (j+1) * chainSensitivity H x (n+1) (j+2) +
        (1-chainRight H x (j+1)) * chainSensitivity H x (n+1) j +
        ((n:ℝ)+1) * (chainSensitivity H x n (j+2) + chainSensitivity H x n j)) := by
  let F := fun y => chainExtension H y (j+2)
  let G := fun y => chainExtension H y j
  let p := fun y => chainRight H y (j+1)
  have hf : ContDiffOn ℝ ∞ F (chainStrip H) := chain_extension_smooth H h _ (by omega)
  have hg : ContDiffOn ℝ ∞ G (chainStrip H) := chain_extension_smooth H h _ (by omega)
  have hp : ContDiffOn ℝ ∞ p (chainStrip H) := (chain_right_smooth H (j+1)).contDiffOn
  have hc := (chain_discount_range H).1
  have hu := chain_strip_open H
  have hr : ‖iteratedFDeriv ℝ (n+1) (fun y => p y * F y) x‖ ≤
      |p x| * chainSensitivity H x (n+1) (j+2) + ((n:ℝ)+1) * chainSensitivity H x n (j+2) :=
    coordinate_iter_product (chainIndex H (j+1),0) hu x hx F hf n
  have hl : ‖iteratedFDeriv ℝ (n+1) (fun y => (1-p y) * G y) x‖ ≤
      |1-p x| * chainSensitivity H x (n+1) j + ((n:ℝ)+1) * chainSensitivity H x n j :=
    complementary_iter_product (chainIndex H (j+1),0) hu x hx G hg n
  have ht : p x ∈ Set.Ioo (0:ℝ) 1 := hx (j+1) (by omega)
  rw [abs_of_pos ht.1] at hr
  rw [abs_of_pos (sub_pos.mpr ht.2)] at hl
  refine le_trans (local_scale_norm hu x hx (fun y => chainExtension H y (j+1))
    (fun y => p y * F y + (1-p y) * G y) _ hc
    (fun y hy => chain_extension_middle H h y hy j hj) (n+1)).le ?_
  refine mul_le_mul_of_nonneg_left ((local_add_norm hu x hx _ _ (hp.mul hf)
    ((contDiffOn_const.sub hp).mul hg) (n+1)).trans ((add_le_add hr hl).trans ?_)) hc
  unfold p
  exact le_of_eq (by ring)

end BanditRLProof.PolicyGradient
