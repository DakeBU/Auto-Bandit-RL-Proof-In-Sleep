import BanditRLProof.OnlineExpConcavity

namespace Tests.OnlineExpConcavityCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_weight_top_unit : expWeight 1 ⊤ = 0 := exp_weight_top 1

theorem verify_exp_weight_top_half : expWeight (1/2) ⊤ = 0 := exp_weight_top (1/2)

theorem verify_exp_weight_real_zero (a : ℝ) : expWeight a (0 : EReal) = 1 := by
  simpa using exp_weight_real a 0

theorem verify_exp_weight_real_unit (a : ℝ) : expWeight a (1 : EReal) = Real.exp (-a) := by
  simpa using exp_weight_real a 1

theorem verify_exp_weight_nonneg_half (z : EReal) : 0 ≤ expWeight (1/2) z := exp_weight_nonneg _ _

theorem verify_exp_weight_nonneg_real (a t : ℝ) : 0 ≤ expWeight a (t : EReal) := exp_weight_nonneg _ _

theorem verify_exp_concave_iff_line (V : Set ℝ) (a : ℝ) (f : ℝ → EReal) (ha : 0 < a) (hb : ∀ x, f x ≠ ⊥) :
    IsExpConcaveOn V a f ↔ Convex ℝ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      u * expWeight a (f x) + v * expWeight a (f y) ≤ expWeight a (f (u • x + v • y)) :=
  @exp_concave_iff ℝ _ _ V a f ha hb

theorem verify_exp_concave_iff_plane (V : Set (EuclideanSpace ℝ (Fin 2))) (a : ℝ) (f : (EuclideanSpace ℝ (Fin 2)) → EReal) (ha : 0 < a) (hb : ∀ x, f x ≠ ⊥) :
    IsExpConcaveOn V a f ↔ Convex ℝ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      u * expWeight a (f x) + v * expWeight a (f y) ≤ expWeight a (f (u • x + v • y)) :=
  @exp_concave_iff (EuclideanSpace ℝ (Fin 2)) _ _ V a f ha hb

end Tests.OnlineExpConcavityCanary
