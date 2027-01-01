import BanditRLProof.OnlineONSCurvature
import Tests.OnlineONSMatrix

namespace Tests.OnlineONSCurvatureCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineONSMatrixCanary

theorem projected_gap_empty
    {μ : ℝ} (hμ : 0 ≤ μ) (x g u : EuclideanSpace ℝ (Fin 0)) :
    matrixModel (onsIncrement μ g) x g x - matrixModel (onsIncrement μ g) x g u =
      inner ℝ g (x-u) - μ / 2 * (inner ℝ g (x-u))^2 :=
  @ons_gap (Fin 0) _ _ μ hμ x g u

theorem projected_gap_plane
    {μ : ℝ} (hμ : 0 ≤ μ) (x g u : EuclideanSpace ℝ (Fin 2)) :
    matrixModel (onsIncrement μ g) x g x - matrixModel (onsIncrement μ g) x g u =
      inner ℝ g (x-u) - μ / 2 * (inner ℝ g (x-u))^2 :=
  @ons_gap (Fin 2) _ _ μ hμ x g u

theorem every_support_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : EuclideanSpace ℝ (Fin 0) → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) :
    directionalGrowth V f μ ↔
      ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x, matrixLower V f x g (onsIncrement μ g) :=
  @equation_7_12 (Fin 0) _ _ V f hf hs μ hμ

theorem every_support_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) :
    directionalGrowth V f μ ↔
      ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x, matrixLower V f x g (onsIncrement μ g) :=
  @equation_7_12 (Fin 2) _ _ V f hf hs μ hμ

theorem relax_parameter_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : EuclideanSpace ℝ (Fin 0) → EReal)
    {μ ν : ℝ} (hg : directionalGrowth V f μ) (hle : ν ≤ μ) :
    directionalGrowth V f ν :=
  @directional_smaller (Fin 0) _ _ V f μ ν hg hle

theorem relax_parameter_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EReal)
    {μ ν : ℝ} (hg : directionalGrowth V f μ) (hle : ν ≤ μ) :
    directionalGrowth V f ν :=
  @directional_smaller (Fin 2) _ _ V f μ ν hg hle

theorem pair_slopes_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : EuclideanSpace ℝ (Fin 0) → EReal)
    {μ : ℝ} (hl : directionalGrowth V f μ) (x u g k : EuclideanSpace ℝ (Fin 0))
    (hx : x ∈ V) (hu : u ∈ V) (hg : g ∈ SourceSubdifferential f x)
    (hk : k ∈ SourceSubdifferential f u) :
    μ / 2 * ((inner ℝ g (x-u))^2 + (inner ℝ k (x-u))^2) ≤ inner ℝ (g-k) (x-u) :=
  @directional_pair (Fin 0) _ _ V f μ hl x u g k hx hu hg hk

theorem pair_slopes_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EReal)
    {μ : ℝ} (hl : directionalGrowth V f μ) (x u g k : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ V) (hu : u ∈ V) (hg : g ∈ SourceSubdifferential f x)
    (hk : k ∈ SourceSubdifferential f u) :
    μ / 2 * ((inner ℝ g (x-u))^2 + (inner ℝ k (x-u))^2) ≤ inner ℝ (g-k) (x-u) :=
  @directional_pair (Fin 2) _ _ V f μ hl x u g k hx hu hg hk

end Tests.OnlineONSCurvatureCanary
