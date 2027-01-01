import BanditRLProof.OnlineHintPath
import BanditRLProof.OnlineMirrorDisplacement

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 91–94.
Account for the prediction and the next hint separately.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset

noncomputable section

namespace BanditRL.OnlineConvex

theorem hinted_round {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {V : Set E} (hv : Convex ℝ V)
    {x z : E} (hx : x ∈ V) (hz : z ∈ V)
    (dx : DifferentiableAt ℝ ψ x) (dz : DifferentiableAt ℝ ψ z)
    {η : ℝ} (hη : 0 < η) {g b c : E} {ℓ : E → ℝ}
    (hg : g ∈ SourceSubdifferential (restrictedPenalty V ℓ) x)
    (hmin : IsMinOn (fun y => divergence ψ y x + η * inner ℝ (g-b+c) y) V z)
    {u : E} (hu : u ∈ V) :
    ℓ x - ℓ u + (inner ℝ c (z-u) - inner ℝ b (x-u)) ≤
      (divergence ψ u x - divergence ψ u z) * η⁻¹ +
      (inner ℝ (g-b) (x-z) - 1/η * divergence ψ z x) := by
  have choice := (scaled_linear_choice ψ V x z (g-b+c) η).mp ⟨hz, hmin⟩
  have opt := (mirror_variation hv dx dz zero_lt_one choice hu).2
  have loss : ℓ x - ℓ u ≤ inner ℝ g (x-u) := by
    have q := hg u
    rw [restricted_eq _ _ hx, restricted_eq _ _ hu, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← neg_sub x u, inner_neg_right] at q
    linarith only [q]
  apply le_of_mul_le_mul_left _ hη
  have cancel :
      η * ((divergence ψ u x - divergence ψ u z) * η⁻¹ +
        (inner ℝ (g-b) (x-z) - 1/η * divergence ψ z x)) =
      divergence ψ u x - divergence ψ u z + η * inner ℝ (g-b) (x-z) - divergence ψ z x := by
    field_simp
    ring
  rw [cancel]
  simp only [one_smul, one_mul, real_inner_smul_left, inner_add_left,
    inner_sub_left, inner_sub_right] at opt loss ⊢
  linarith only [opt, mul_le_mul_of_nonneg_left loss hη.le]

theorem hinted_charge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} (h₀ : x₀ ∈ V ∩ interior X)
    {η : ℕ → ℝ} {g b x : ℕ → E} {T : ℕ}
    (h : hintedPath ψ V x₀ η g b x T)
    {t : ℕ} (ht : t < T) (hη : 0 < η t) :
    let e := g t - b t
    let B := dualSize p e
    let C := dualSize p (e + b (t+1))
    inner ℝ e (x t - x (t+1)) - 1 / η t * divergence ψ (x (t+1)) (x t) ≤
      η t * (B^2 - max (B-C) 0 ^ 2) / (2*μ) ∧
    η t * (B^2 - max (B-C) 0 ^ 2) / (2*μ) ≤ η t * B * min B (2*C) / (2*μ) := by
  have hx := hinted_path_interior m h₀ h t ht.le
  have hz := hinted_path_interior m h₀ h (t+1) ht
  have dx := m.1.2.1.differentiableAt (isOpen_interior.mem_nhds hx.2)
  have dz := m.1.2.1.differentiableAt (isOpen_interior.mem_nhds hz.2)
  exact adjusted_update_charge m.2.1 m.2.2.1 m.1.2.2.2.2.1 m.2.2.2.2
    hx.1 hz.1 dx dz hη (g t - b t) (b (t+1)) (h.2.2.2 t ht).2

end BanditRL.OnlineConvex
