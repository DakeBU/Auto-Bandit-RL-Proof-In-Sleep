import BanditRLProof.OnlineONSMatrix

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 122, Algorithm 7.6, Equation (7.12) and the bound before Lemma 7.29.
Quantify the directional lower bound over all feasible pairs and every supporting slope.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def directionalGrowth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal) (μ : ℝ) : Prop :=
  ∀ x ∈ V, ∀ u ∈ V, ∀ g ∈ SourceSubdifferential f x,
    (f x).toReal - (f u).toReal ≤ inner ℝ g (x-u) - μ / 2 * (inner ℝ g (x-u))^2

theorem ons_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (x g u : EuclideanSpace ℝ ι) :
    matrixModel (onsIncrement μ g) x g x - matrixModel (onsIncrement μ g) x g u =
      inner ℝ g (x-u) - μ / 2 * (inner ℝ g (x-u))^2 := by
  rw [ons_model hμ,ons_model hμ]
  simp only [inner_sub_right]
  ring

theorem equation_7_12 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) :
    directionalGrowth V f μ ↔
      ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x, matrixLower V f x g (onsIncrement μ g) := by
  constructor
  · intro hl x hx g hg
    apply (equation_7_10 V f hf hs x g _).mpr
    refine ⟨hx,hg,ons_psd hμ.le g,fun u hu => ?_⟩
    rw [ons_gap hμ.le]
    exact hl x hx u hu g hg
  · intro hl x hx u hu g hg
    rw [← ons_gap hμ.le]
    exact ((equation_7_10 V f hf hs x g _).mp (hl x hx g hg)).2.2.2 u hu

theorem directional_smaller {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    {μ ν : ℝ} (hg : directionalGrowth V f μ) (hle : ν ≤ μ) :
    directionalGrowth V f ν := by
  intro x hx u hu g h
  exact (hg x hx u hu g h).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith : ν / 2 ≤ μ / 2)
      (sq_nonneg _)) _)

theorem directional_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    {μ : ℝ} (hl : directionalGrowth V f μ) (x u g k : EuclideanSpace ℝ ι)
    (hx : x ∈ V) (hu : u ∈ V) (hg : g ∈ SourceSubdifferential f x)
    (hk : k ∈ SourceSubdifferential f u) :
    μ / 2 * ((inner ℝ g (x-u))^2 + (inner ℝ k (x-u))^2) ≤ inner ℝ (g-k) (x-u) := by
  have h := hl x hx u hu g hg
  have k' := hl u hu x hx k hk
  rw [inner_sub_left]
  simp only [inner_sub_right] at h k' ⊢
  linarith only [h,k']

end BanditRL.OnlineLearning.Leader
