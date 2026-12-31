import BanditRLProof.OnlineExactDecisions
import Tests.OnlineLossCurvature

namespace Tests.OnlineExactDecisionsCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineLossCurvatureCanary

theorem cast_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 1)
    {i : ℕ} (hi : i ≤ 1) {z : E} (hz : z ∈ V) :
    ((∑ j ∈ range i, (ℓ j z).toReal : ℝ) : EReal) = ∑ j ∈ range i, ℓ j z :=
  curved_cast h hi hz

theorem cast_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (h : curvedLosses V ℓ μ 5)
    {i : ℕ} (hi : i ≤ 5) {z : E} (hz : z ∈ V) :
    ((∑ j ∈ range i, (ℓ j z).toReal : ℝ) : EReal) = ∑ j ∈ range i, ℓ j z :=
  curved_cast h hi hz

theorem closed_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (hc : IsClosed V) (h : curvedLosses V ℓ μ 1) {i : ℕ} (hi : i ≤ 1) :
    LowerSemicontinuousOn (fun z => ∑ j ∈ range i, (ℓ j z).toReal) V :=
  closed_prefix hc h hi

theorem closed_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} (hc : IsClosed V) (h : curvedLosses V ℓ μ 5) {i : ℕ} (hi : i ≤ 5) :
    LowerSemicontinuousOn (fun z => ∑ j ∈ range i, (ℓ j z).toReal) V :=
  closed_prefix hc h hi

theorem first_first (V : Set Bool) (ℓ : ℕ → Bool → EReal) :
    choices V 0 ℓ 0 = V :=
  empty_choices V ℓ

theorem first_later (V : Set ℝ) (ℓ : ℕ → ℝ → EReal) :
    choices V 0 ℓ 0 = V :=
  empty_choices V ℓ

theorem choices_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 0)
    (h0 : 0 < 0 → 0 < μ 0) :
    (∃ x, play V 0 ℓ x (0+1)) ∧ ∀ i < 0, ∃! z, z ∈ choices V 0 ℓ (i+1) :=
  exact_decisions hn hc hv h h0

theorem choices_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5)
    (h0 : 0 < 5 → 0 < μ 0) :
    (∃ x, play V 0 ℓ x (5+1)) ∧ ∀ i < 5, ∃! z, z ∈ choices V 0 ℓ (i+1) :=
  exact_decisions hn hc hv h h0

end Tests.OnlineExactDecisionsCanary
