import BanditRLProof.OnlineWeightedProjection
import Tests.OnlineQuadraticTrace
import Tests.OnlineQuadraticTransfer

namespace Tests.OnlineWeightedProjectionCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineQuadraticTraceCanary
open Tests.OnlineQuadraticTransferCanary

theorem expand_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z : E) :
    ∑ j ∈ range 0, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range 0, μ j) / 2 * ‖z‖^2 -
        inner ℝ (∑ j ∈ range 0, (μ j • x j - BanditRL.OnlineKTRate.vec (g j))) z +
        ∑ j ∈ range 0, μ j / 2 * ‖x j‖^2 :=
  quad_expand μ x g 0 z

theorem expand_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z : E) :
    ∑ j ∈ range 4, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range 4, μ j) / 2 * ‖z‖^2 -
        inner ℝ (∑ j ∈ range 4, (μ j • x j - BanditRL.OnlineKTRate.vec (g j))) z +
        ∑ j ∈ range 4, μ j / 2 * ‖x j‖^2 :=
  quad_expand μ x g 4 z

theorem square_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 1, μ j) (z : E) :
    let c := quadCenter μ x g 1
    ∑ j ∈ range 1, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range 1, μ j) / 2 * (‖c-z‖^2 - ‖c‖^2) +
        ∑ j ∈ range 1, μ j / 2 * ‖x j‖^2 :=
  quad_square μ x g 1 hp z

theorem square_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 4, μ j) (z : E) :
    let c := quadCenter μ x g 4
    ∑ j ∈ range 4, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range 4, μ j) / 2 * (‖c-z‖^2 - ‖c‖^2) +
        ∑ j ∈ range 4, μ j / 2 * ‖x j‖^2 :=
  quad_square μ x g 4 hp z

theorem order_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 1, μ j) (z y : E) :
    obj 0 (quadLoss μ x g) 1 z ≤ obj 0 (quadLoss μ x g) 1 y ↔
      ‖quadCenter μ x g 1-z‖ ≤ ‖quadCenter μ x g 1-y‖ :=
  quad_order μ x g 1 hp z y

theorem order_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 3, μ j) (z y : E) :
    obj 0 (quadLoss μ x g) 3 z ≤ obj 0 (quadLoss μ x g) 3 y ↔
      ‖quadCenter μ x g 3-z‖ ≤ ‖quadCenter μ x g 3-y‖ :=
  quad_order μ x g 3 hp z y

theorem projection_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : BanditRL.OnlineGradientDescent.Domain E) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 1, μ j) :
    choices V.carrier 0 (quadLoss μ x g) 1 = {BanditRL.OnlineGradientDescent.project V (quadCenter μ x g 1)} :=
  equation_7_9 V μ x g 1 hp

theorem projection_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : BanditRL.OnlineGradientDescent.Domain E) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hp : 0 < ∑ j ∈ range 4, μ j) :
    choices V.carrier 0 (quadLoss μ x g) 4 = {BanditRL.OnlineGradientDescent.project V (quadCenter μ x g 4)} :=
  equation_7_9 V μ x g 4 hp

end Tests.OnlineWeightedProjectionCanary
