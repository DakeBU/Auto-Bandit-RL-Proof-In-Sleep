import BanditRLProof.OnlineExactStability
import Tests.OnlineLossCurvature
import Tests.OnlineExactDecisions

namespace Tests.OnlineExactStabilityCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineLossCurvatureCanary
open Tests.OnlineExactDecisionsCanary

theorem stability_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 1)
    (h0 : 0 < 1 → 0 < μ 0) {i : ℕ} (hi : i < 1)
    {x y : E} (hx : x ∈ choices V 0 ℓ i) (hy : y ∈ V) (g : E →L[ℝ] ℝ)
    (hg : ∀ z, ℓ i x + (g (z-x) : EReal) ≤ ℓ i z) :
    (obj 0 ℓ i x).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i x).toReal ≤
      ‖g‖^2 / (2 * ∑ j ∈ range (i+1), μ j) :=
  exact_stability hn hv h h0 hi hx hy g hg

theorem stability_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5)
    (h0 : 0 < 5 → 0 < μ 0) {i : ℕ} (hi : i < 5)
    {x y : E} (hx : x ∈ choices V 0 ℓ i) (hy : y ∈ V) (g : E →L[ℝ] ℝ)
    (hg : ∀ z, ℓ i x + (g (z-x) : EReal) ≤ ℓ i z) :
    (obj 0 ℓ i x).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i x).toReal ≤
      ‖g‖^2 / (2 * ∑ j ∈ range (i+1), μ j) :=
  exact_stability hn hv h h0 hi hx hy g hg

theorem sum_first {E : Type*} {V : Set E} {ℓ : ℕ → E → EReal}
    {x : ℕ → E} (hx : play V 0 ℓ x 0) {u : E} (hu : u ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < 0, ∀ y ∈ V,
      (obj 0 ℓ i (x i)).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i (x i)).toReal ≤ c i) :
    (∑ i ∈ range 0, (ℓ i (x i)).toReal) - (obj 0 ℓ 0 u).toReal ≤ ∑ i ∈ range 0, c i :=
  chain_comparator hx hu c hs

theorem sum_later {E : Type*} {V : Set E} {ℓ : ℕ → E → EReal}
    {x : ℕ → E} (hx : play V 0 ℓ x 5) {u : E} (hu : u ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < 5, ∀ y ∈ V,
      (obj 0 ℓ i (x i)).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i (x i)).toReal ≤ c i) :
    (∑ i ∈ range 5, (ℓ i (x i)).toReal) - (obj 0 ℓ 5 u).toReal ≤ ∑ i ∈ range 5, c i :=
  chain_comparator hx hu c hs

theorem bounded_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 1) (h0 : 0 < 1 → 0 < μ 0)
    {x : ℕ → E} (hx : play V 0 ℓ x 1) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < 1, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 1 ≤
      1/2 * ∑ i ∈ range 1, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  exact_regret hv h h0 hx hu g hg

theorem bounded_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5) (h0 : 0 < 5 → 0 < μ 0)
    {x : ℕ → E} (hx : play V 0 ℓ x 5) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < 5, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 5 ≤
      1/2 * ∑ i ∈ range 5, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  exact_regret hv h h0 hx hu g hg

end Tests.OnlineExactStabilityCanary
