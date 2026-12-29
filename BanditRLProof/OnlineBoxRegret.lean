import BanditRLProof.OnlineBoxLinear

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
Use global supports at the actual decisions. Properness and global supports at the played points and comparator ensure finite loss values there. This yields the regret of Theorem 4.32.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem box_loss_comparison {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (loss : ℕ → EuclideanSpace ℝ ι → EReal) (T : ℕ)
    (hsub : ∀ t < T, SourceProper (loss t) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) → (SourceSubdifferential (loss t) z).Nonempty)
    (hlegal : ∀ t < T, g t ∈ SourceSubdifferential (loss t) (boxPath a b x₁ g t))
    (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i)) :
    (∑ t ∈ range T, (loss t (boxPath a b x₁ g t)).toReal) -
        (∑ t ∈ range T, (loss t u).toReal) ≤
      ∑ t ∈ range T, inner ℝ (g t) (boxPath a b x₁ g t - u) := by
  let V : OnlineGradientDescent.Domain (EuclideanSpace ℝ ι) :=
    ⟨{u},singleton_nonempty _,isClosed_singleton,convex_singleton _⟩
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have e := hsub t (mem_range.mp ht)
  have hf : OnlineSubgradientDescent.SubdifferentiableOn V (loss t) := by
    refine ⟨e.1,?_⟩
    intro z hz
    have he : z = u := hz
    exact e.2 z (he.symm ▸ hu)
  exact OnlineLinearization.support_gap V _ hf _ _ u (mem_singleton _)
    (hlegal t (mem_range.mp ht))

theorem source_theorem4_32 {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    (loss : ℕ → EuclideanSpace ℝ ι → EReal) (T : ℕ)
    (hconvex : ∀ t < T, IsConvexExtended (loss t))
    (hsub : ∀ t < T, SourceProper (loss t) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) → (SourceSubdifferential (loss t) z).Nonempty)
    (hlegal : ∀ t < T, g t ∈ SourceSubdifferential (loss t) (boxPath a b x₁ g t))
    (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i)) :
    (∑ t ∈ range T, (loss t (boxPath a b x₁ g t)).toReal) -
        (∑ t ∈ range T, (loss t u).toReal) ≤
      Real.sqrt 2 * ∑ i, (b i - a i) * Real.sqrt (∑ t ∈ range T, (g t i)^2) := by
  -- The global support comparisons already give the needed linearization.
  have _sourceConvex := hconvex
  exact (box_loss_comparison a b x₁ g loss T hsub hlegal u hu).trans
    (box_linear_regret a b x₁ g hx u hu T)

end BanditRL.OnlineAdaGrad
