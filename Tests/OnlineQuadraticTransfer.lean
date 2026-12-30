import BanditRLProof.OnlineQuadraticTransfer
import Tests.OnlineQuadraticTrace

namespace Tests.OnlineQuadraticTransferCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineQuadraticTraceCanary

theorem single_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → EReal} (hc : normCurvature (fun z => ‖z‖) f V 0)
    {p u : E} (hp : p ∈ V) (hu : u ∈ V) (L : E →L[ℝ] ℝ)
    (hs : ∀ z, f p + (L (z-p) : EReal) ≤ f z) :
    (f p).toReal - (f u).toReal ≤ L (p-u) - 0 / 2 * ‖p-u‖^2 :=
  quad_gap hc hp hu L hs

theorem single_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → EReal} (hc : normCurvature (fun z => ‖z‖) f V 3)
    {p u : E} (hp : p ∈ V) (hu : u ∈ V) (L : E →L[ℝ] ℝ)
    (hs : ∀ z, f p + (L (z-p) : EReal) ≤ f z) :
    (f p).toReal - (f u).toReal ≤ L (p-u) - 3 / 2 * ‖p-u‖^2 :=
  quad_gap hc hp hu L hs

theorem transfer_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} (ht : quadTrace V ψ ℓ μ x g 0)
    (hc : ∀ i < 0, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    {u : E} (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 0 ≤
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (quadLoss μ x g i z).toReal) x u 0 :=
  quad_transfer ht hc hu

theorem transfer_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} (ht : quadTrace V ψ ℓ μ x g 5)
    (hc : ∀ i < 5, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    {u : E} (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 5 ≤
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (quadLoss μ x g i z).toReal) x u 5 :=
  quad_transfer ht hc hu

theorem chord_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (hm : 0 ≤ μ 0) :
    normCurvature (fun z => ‖z‖) (quadLoss μ x g 0) V (μ 0) :=
  quad_chord hv μ x g 0 hm

theorem chord_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (hm : 0 ≤ μ 3) :
    normCurvature (fun z => ‖z‖) (quadLoss μ x g 3) V (μ 3) :=
  quad_chord hv μ x g 3 hm

theorem affine_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z u : E) :
    (quadLoss μ x g 0 u).toReal =
      (quadLoss μ x g 0 z).toReal +
        (g 0 + μ 0 • InnerProductSpace.toDual ℝ E (z-x 0)) (u-z) + μ 0 / 2 * ‖u-z‖^2 :=
  quad_tangent μ x g 0 z u

theorem affine_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (z u : E) :
    (quadLoss μ x g 4 u).toReal =
      (quadLoss μ x g 4 z).toReal +
        (g 4 + μ 4 • InnerProductSpace.toDual ℝ E (z-x 4)) (u-z) + μ 4 / 2 * ‖u-z‖^2 :=
  quad_tangent μ x g 4 z u

end Tests.OnlineQuadraticTransferCanary
