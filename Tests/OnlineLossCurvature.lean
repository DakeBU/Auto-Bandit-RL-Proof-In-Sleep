import BanditRLProof.OnlineLossCurvature

namespace Tests.OnlineLossCurvatureCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader

theorem restrict_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 0) :
    supportedLosses V ℓ 0 :=
  curved_restrict h

theorem restrict_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 5) :
    supportedLosses V ℓ 5 :=
  curved_restrict h

theorem totals_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 0) :
    (∀ i < 0, 0 < ∑ j ∈ range (i+1), μ j) ↔ (0 < 0 → 0 < μ 0) :=
  positive_totals h

theorem totals_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 5) :
    (∀ i < 5, 0 < ∑ j ∈ range (i+1), μ j) ↔ (0 < 5 → 0 < μ 0) :=
  positive_totals h

theorem curved_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 1) {i : ℕ} (hi : i ≤ 1) :
    normCurvature (fun z => ‖z‖) (fun z => ∑ j ∈ range i, ℓ j z) V
      (∑ j ∈ range i, μ j) :=
  curved_total hn hv h hi

theorem curved_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5) {i : ℕ} (hi : i ≤ 5) :
    normCurvature (fun z => ‖z‖) (fun z => ∑ j ∈ range i, ℓ j z) V
      (∑ j ∈ range i, μ j) :=
  curved_total hn hv h hi

theorem chord_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {F : E → EReal} {f : E → ℝ}
    (hs : normCurvature (fun z => ‖z‖) F V 0)
    (he : ∀ z ∈ V, (f z : EReal) = F z) : StrongConvexOn V 0 f :=
  chord_restriction hs he

theorem chord_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {F : E → EReal} {f : E → ℝ}
    (hs : normCurvature (fun z => ‖z‖) F V 2)
    (he : ∀ z ∈ V, (f z : EReal) = F z) : StrongConvexOn V 2 f :=
  chord_restriction hs he

end Tests.OnlineLossCurvatureCanary
