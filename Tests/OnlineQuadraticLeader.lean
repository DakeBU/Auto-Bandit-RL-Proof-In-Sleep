import BanditRLProof.OnlineQuadraticLeader
import Tests.OnlineQuadraticTrace
import Tests.OnlineQuadraticTransfer
import Tests.OnlineWeightedProjection

namespace Tests.OnlineQuadraticLeaderCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineQuadraticTraceCanary
open Tests.OnlineQuadraticTransferCanary
open Tests.OnlineWeightedProjectionCanary

theorem generate_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : BanditRL.OnlineGradientDescent.Domain E) (ℓ : ℕ → E → EReal) (μ : ℕ → ℝ)
    (hs : ∀ i < 1, ∀ y ∈ V.carrier, ∃ L : E →L[ℝ] ℝ,
      ∀ z, ℓ i y + (L (z-y) : EReal) ≤ ℓ i z)
    (hp : ∀ i < 1, 0 < i → 0 < ∑ j ∈ range i, μ j) {p : E} (hx : p ∈ V.carrier) :
    ∃ x g, x 0 = p ∧ quadTrace V.carrier 0 ℓ μ x g 1 :=
  quad_generate V ℓ μ 1 hs hp hx

theorem generate_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : BanditRL.OnlineGradientDescent.Domain E) (ℓ : ℕ → E → EReal) (μ : ℕ → ℝ)
    (hs : ∀ i < 6, ∀ y ∈ V.carrier, ∃ L : E →L[ℝ] ℝ,
      ∀ z, ℓ i y + (L (z-y) : EReal) ≤ ℓ i z)
    (hp : ∀ i < 6, 0 < i → 0 < ∑ j ∈ range i, μ j) {p : E} (hx : p ∈ V.carrier) :
    ∃ x g, x 0 = p ∧ quadTrace V.carrier 0 ℓ μ x g 6 :=
  quad_generate V ℓ μ 6 hs hp hx

theorem family_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hm : ∀ i < 0, 0 ≤ μ i) : curvedLosses V (quadLoss μ x g) μ 0 :=
  quad_family hv μ x g 0 hm

theorem family_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ)
    (hm : ∀ i < 4, 0 ≤ μ i) : curvedLosses V (quadLoss μ x g) μ 4 :=
  quad_family hv μ x g 4 hm

theorem regret_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {x : ℕ → E}
    {g : ℕ → E →L[ℝ] ℝ} (hv : Convex ℝ V) (ht : quadTrace V 0 ℓ μ x g 0)
    (hc : ∀ i < 0, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    (hp : ∀ i < 0, 0 < ∑ j ∈ range (i+1), μ j) {u : E} (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 0 ≤
      1/2 * ∑ i ∈ range 0, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  quad_regret hv ht hc hp hu

theorem regret_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {x : ℕ → E}
    {g : ℕ → E →L[ℝ] ℝ} (hv : Convex ℝ V) (ht : quadTrace V 0 ℓ μ x g 5)
    (hc : ∀ i < 5, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    (hp : ∀ i < 5, 0 < ∑ j ∈ range (i+1), μ j) {u : E} (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 5 ≤
      1/2 * ∑ i ∈ range 5, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  quad_regret hv ht hc hp hu

theorem obstruction_first (x : ℕ → ℝ) (g : ℕ → ℝ →L[ℝ] ℝ) :
    choices Set.univ (fun _ z => z) (quadLoss 0 x g) 0 = ∅ :=
  quad_empty_penalty 0 x g

theorem obstruction_later (x : ℕ → ℝ) (g : ℕ → ℝ →L[ℝ] ℝ) :
    choices Set.univ (fun _ z => z) (quadLoss (fun _ => 1) x g) 0 = ∅ :=
  quad_empty_penalty (fun _ => 1) x g

end Tests.OnlineQuadraticLeaderCanary
