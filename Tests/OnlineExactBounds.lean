import BanditRLProof.OnlineExactBounds
import Tests.OnlineLossCurvature
import Tests.OnlineExactDecisions
import Tests.OnlineExactStability

namespace Tests.OnlineExactBoundsCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineLossCurvatureCanary
open Tests.OnlineExactDecisionsCanary
open Tests.OnlineExactStabilityCanary

theorem all_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 1)
    (hp : ∀ i < 1, 0 < ∑ j ∈ range (i+1), μ j) :
    (∀ p ∈ V, ∃ x, x 0 = p ∧ play V 0 ℓ x (1+1)) ∧
    (∀ i < 1, ∃! z, z ∈ choices V 0 ℓ (i+1)) ∧
    ∀ x, play V 0 ℓ x 1 → ∀ u ∈ V, ∀ g : ℕ → E →L[ℝ] ℝ,
      (∀ i < 1, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) →
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 1 ≤
        1/2 * ∑ i ∈ range 1, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  corollary_7_25 hn hc hv h hp

theorem all_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5)
    (hp : ∀ i < 5, 0 < ∑ j ∈ range (i+1), μ j) :
    (∀ p ∈ V, ∃ x, x 0 = p ∧ play V 0 ℓ x (5+1)) ∧
    (∀ i < 5, ∃! z, z ∈ choices V 0 ℓ (i+1)) ∧
    ∀ x, play V 0 ℓ x 5 → ∀ u ∈ V, ∀ g : ℕ → E →L[ℝ] ℝ,
      (∀ i < 5, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) →
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 5 ≤
        1/2 * ∑ i ∈ range 5, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) :=
  corollary_7_25 hn hc hv h hp

theorem logarithmic_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 1) {m : ℝ} (hm : 0 < m) (hl : ∀ i < 1, m ≤ μ i)
    {x : ℕ → E} (hx : play V 0 ℓ x 1) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < 1, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z)
    (G : ℝ) (hb : ∀ i < 1, ‖g i‖ ≤ G) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 1 ≤
      G^2 / (2*m) * (1 + Real.log (1 : ℕ)) :=
  exact_logarithm hv h hm hl hx hu g hg G hb

theorem logarithmic_later {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ 5) {m : ℝ} (hm : 0 < m) (hl : ∀ i < 5, m ≤ μ i)
    {x : ℕ → E} (hx : play V 0 ℓ x 5) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < 5, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z)
    (G : ℝ) (hb : ∀ i < 5, ‖g i‖ ≤ G) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) x u 5 ≤
      G^2 / (2*m) * (1 + Real.log (5 : ℕ)) :=
  exact_logarithm hv h hm hl hx hu g hg G hb

theorem affine_first :
    curvedLosses univ (fun _ (z : ℝ) => (z : EReal)) (fun _ => 0) 0 :=
  affine_zero_curvature 0

theorem affine_later :
    curvedLosses univ (fun _ (z : ℝ) => (z : EReal)) (fun _ => 0) 5 :=
  affine_zero_curvature 5

theorem failure_first :
    let ℓ : ℕ → ℝ → EReal := fun _ z => (z : EReal)
    let g := ContinuousLinearMap.id ℝ ℝ
    play univ 0 ℓ (fun _ => 0) 1 ∧
    (∀ z, ℓ 0 0 + (g (z-0) : EReal) ≤ ℓ 0 z) ∧
    (‖g‖^2 / (2 * (0:ℝ))) <
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) (fun _ => 0) (-1) 1 ∧
    choices univ 0 ℓ 1 = ∅ :=
  zero_start_failure 0 (-1) (by norm_num)

theorem failure_later :
    let ℓ : ℕ → ℝ → EReal := fun _ z => (z : EReal)
    let g := ContinuousLinearMap.id ℝ ℝ
    play univ 0 ℓ (fun _ => 1) 1 ∧
    (∀ z, ℓ 0 1 + (g (z-1) : EReal) ≤ ℓ 0 z) ∧
    (‖g‖^2 / (2 * (0:ℝ))) <
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (ℓ i z).toReal) (fun _ => 1) (-2) 1 ∧
    choices univ 0 ℓ 1 = ∅ :=
  zero_start_failure 1 (-2) (by norm_num)

end Tests.OnlineExactBoundsCanary
