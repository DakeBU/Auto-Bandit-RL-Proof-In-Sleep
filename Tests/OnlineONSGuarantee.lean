import BanditRLProof.OnlineONSGuarantee
import Tests.OnlineONSMatrix
import Tests.OnlineONSCurvature
import Tests.OnlineONSDecisions

namespace Tests.OnlineONSGuaranteeCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineONSMatrixCanary
open Tests.OnlineONSCurvatureCanary
open Tests.OnlineONSDecisionsCanary

theorem prescribed_feedback_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (G : ℕ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) (T : ℕ) :
    ∃ x, onsDecisions V ρ μ x (fun i => G i (x i)) T :=
  @ons_generate (Fin 0) _ _ V hn hc hv ρ μ hρ hμ G T

theorem prescribed_feedback_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (G : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    ∃ x, onsDecisions V ρ μ x (fun i => G i (x i)) T :=
  @ons_generate (Fin 2) _ _ V hn hc hv ρ μ hρ hμ G T

theorem legal_feedback_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 0) → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty) :
    ∃ x g, onsDecisions V ρ μ x g T ∧ ∀ i < T,
      (∃ r : ℝ, f i (x i) = r) ∧ g i ∈ SourceSubdifferential (f i) (x i) :=
  @algorithm_7_6 (Fin 0) _ _ V hn hc hv ρ μ hρ hμ f T hf

theorem legal_feedback_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty) :
    ∃ x g, onsDecisions V ρ μ x g T ∧ ∀ i < T,
      (∃ r : ℝ, f i (x i) = r) ∧ g i ∈ SourceSubdifferential (f i) (x i) :=
  @algorithm_7_6 (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f T hf

theorem matrix_scaling_empty
    (ρ μ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ) :
    newtonMatrix ρ (fun i => onsIncrement μ (g i)) t =
      ρ • (1 : Matrix (Fin 0) (Fin 0) ℝ) + μ • ∑ i ∈ range t, rankOneGram (g i).ofLp :=
  @ons_matrix (Fin 0) _ _ ρ μ g t

theorem matrix_scaling_plane
    (ρ μ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    newtonMatrix ρ (fun i => onsIncrement μ (g i)) t =
      ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + μ • ∑ i ∈ range t, rankOneGram (g i).ofLp :=
  @ons_matrix (Fin 2) _ _ ρ μ g t

theorem charge_sum_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 0) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T,
          matrixNorm (newtonMatrix ρ (fun i => onsIncrement μ (g i)) (i+1))⁻¹ (g i)^2 :=
  @ons_regret (Fin 0) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

theorem charge_sum_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T,
          matrixNorm (newtonMatrix ρ (fun i => onsIncrement μ (g i)) (i+1))⁻¹ (g i)^2 :=
  @ons_regret (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

end Tests.OnlineONSGuaranteeCanary
