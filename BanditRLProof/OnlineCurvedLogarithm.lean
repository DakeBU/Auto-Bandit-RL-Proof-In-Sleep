import BanditRLProof.OnlineCurvedEnergy

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8, Definition 4.26 and Problem 4.3, pp. 37–38, 43–45, 49.
Use the open-neighborhood Lipschitz condition of Corollary 4.8 for the inverse-time descent guarantee of Problem 4.3.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem problem_4_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hc : ∀ t < T, curvature (loss t) V.carrier μ)
    (hp : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (L : ℝ≥0) (ho : ∀ t < T, ∃ U, IsOpen U ∧ V.carrier ⊆ U ∧ SourceLipschitzOn (loss t) U L)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep (fun _ => μ)) loss x₁ p u T ≤
      curvedLogBound μ s (L : ℝ) (∑ t ∈ range T, (loss t u).toReal) := by
  have hg (t : ℕ) (ht : t < T) : ‖selected V (curvedStep (fun _ => μ)) loss x₁ p t‖ ≤ L :=
    support_open V _ L (ho t ht) _ (output_mem V _ loss x₁ p hx t) _ (hp t ht)
  simpa only [costAbove,sub_zero] using curved_small_loss V μ s hm hs loss x₁ p T hx hf hc hp
    (fun _ => 0) (fun t ht y => by simpa using hn t ht y) L hg u hu

theorem problem_4_3_large {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hc : ∀ t < T, curvature (loss t) V.carrier μ)
    (hp : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (L : ℝ≥0) (ho : ∀ t < T, ∃ U, IsOpen U ∧ V.carrier ⊆ U ∧ SourceLipschitzOn (loss t) U L)
    (u : E) (hu : u ∈ V.carrier)
    (huge : 1 ≤ (∑ t ∈ range T, (loss t u).toReal)) :
    regret V (curvedStep (fun _ => μ)) loss x₁ p u T ≤
      ((curvedLogBound μ s (L : ℝ) 0 / Real.log 2 + (L : ℝ)^2/μ) * Real.log (1+(∑ t ∈ range T, (loss t u).toReal))) := by
  exact (problem_4_3 V μ s hm hs loss x₁ p T hx hf hc hp hn L ho u hu).trans
    (curved_log_order μ s hm hs L _ huge)

end BanditRL.OnlineSubgradientPolicy
