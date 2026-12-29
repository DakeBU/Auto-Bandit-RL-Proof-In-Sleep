import BanditRLProof.RL.ChainForcing

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Apply the finite comparison at each order with the same final order parameter. Specialize to the initial state.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_derivative_profile (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (hp : ∀ j < H, chainRight H x (j+1) ≤ 1/4)
    (k m : ℕ) (hm : m ≤ k) :
    ∀ i ≤ H+1, chainSensitivity H x m i ≤ chainScale H k m * chainWeight H i := by
  induction m with
  | zero =>
    intro i hi
    simpa [chainScale] using chain_sensitivity_base H h x hx hp i hi
  | succ m ih =>
    have hv := ih (by omega)
    apply chain_comparison H (chainRight H x) (chainSensitivity H x (m+1))
      (chainScale H k (m+1)) (chain_scale_nonneg _ _ _)
      (fun j hj => ⟨(hx (j+1) (by omega)).1.le,hp j hj⟩)
    · rw [chain_sensitivity_left H h x hx]
      exact le_add_of_nonneg_left (sub_nonneg.mpr (chain_scale_left H k (m+1)))
    · intro j hj
      apply (chain_sensitivity_middle H h x hx m j hj).trans
      have he := chain_scale_forcing H k m j hm _ _ (hv (j+2) (by omega)) (hv j (by omega))
      rw [mul_add]
      exact (add_comm _ _).le.trans (add_le_add he le_rfl)
    · exact (chain_sensitivity_terminal H h x hx m).trans
        (chain_scale_terminal H k (m+1) (by omega))

theorem chain_derivative_start (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (hp : ∀ j < H, chainRight H x (j+1) ≤ 1/4)
    (k : ℕ) :
    chainSensitivity H x k 0 ≤ (((H:ℝ)+1)^2 / 3^H) * (4*((H:ℝ)+1)*(k:ℝ))^k := by
  apply (chain_derivative_profile H h x hx hp k k le_rfl 0 (by omega)).trans
  unfold chainScale
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold chainWeight
  rw [pow_succ,pow_zero]
  field_simp
  nlinarith

end BanditRLProof.PolicyGradient
