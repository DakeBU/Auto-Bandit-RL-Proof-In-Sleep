import BanditRLProof.OnlineQuadraticTrace

namespace Tests.OnlineQuadraticTraceCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader

theorem objective_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℕ → E → ℝ) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z : E) :
    obj ψ (quadLoss μ x g) 0 z =
      ((ψ 0 z + ∑ j ∈ range 0, (g j z + μ j / 2 * ‖z-x j‖^2) : ℝ) : EReal) :=
  quad_objective ψ μ x g 0 z

theorem objective_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℕ → E → ℝ) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z : E) :
    obj ψ (quadLoss μ x g) 4 z =
      ((ψ 4 z + ∑ j ∈ range 4, (g j z + μ j / 2 * ‖z-x j‖^2) : ℝ) : EReal) :=
  quad_objective ψ μ x g 4 z

theorem rule_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) :
    quadTrace V ψ ℓ μ x g 1 ↔
      ∀ i < 1, x i ∈ V ∧
        IsMinOn (fun z => ψ i z + ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2)) V (x i) ∧
        ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z :=
  algorithm_7_5 V ψ ℓ μ x g 1

theorem rule_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) :
    quadTrace V ψ ℓ μ x g 5 ↔
      ∀ i < 5, x i ∈ V ∧
        IsMinOn (fun z => ψ i z + ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2)) V (x i) ∧
        ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z :=
  algorithm_7_5 V ψ ℓ μ x g 5

theorem prefix_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ χ : ℕ → E → ℝ) (μ ν : ℕ → ℝ) (x y : ℕ → E)
    (g k : ℕ → E →L[ℝ] ℝ) (hp : ∀ z ∈ V, ψ 0 z = χ 0 z)
    (he : ∀ j < 0, μ j = ν j ∧ x j = y j ∧ g j = k j) :
    choices V ψ (quadLoss μ x g) 0 = choices V χ (quadLoss ν y k) 0 :=
  quad_past V ψ χ μ ν x y g k 0 hp he

theorem prefix_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ χ : ℕ → E → ℝ) (μ ν : ℕ → ℝ) (x y : ℕ → E)
    (g k : ℕ → E →L[ℝ] ℝ) (hp : ∀ z ∈ V, ψ 6 z = χ 6 z)
    (he : ∀ j < 6, μ j = ν j ∧ x j = y j ∧ g j = k j) :
    choices V ψ (quadLoss μ x g) 6 = choices V χ (quadLoss ν y k) 6 :=
  quad_past V ψ χ μ ν x y g k 6 hp he

theorem append_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} (ht : quadTrace V ψ ℓ μ x g 0)
    {z : E} (hz : z ∈ choices V ψ (quadLoss μ x g) 0) (L : E →L[ℝ] ℝ)
    (hL : ∀ w, ℓ 0 z + (L (w-z) : EReal) ≤ ℓ 0 w) :
    quadTrace V ψ ℓ μ (Function.update x 0 z) (Function.update g 0 L) (0+1) :=
  quad_append ht hz L hL

theorem append_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} (ht : quadTrace V ψ ℓ μ x g 4)
    {z : E} (hz : z ∈ choices V ψ (quadLoss μ x g) 4) (L : E →L[ℝ] ℝ)
    (hL : ∀ w, ℓ 4 z + (L (w-z) : EReal) ≤ ℓ 4 w) :
    quadTrace V ψ ℓ μ (Function.update x 4 z) (Function.update g 4 L) (4+1) :=
  quad_append ht hz L hL

end Tests.OnlineQuadraticTraceCanary
