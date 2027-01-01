import BanditRLProof.OnlineExpConvexity

namespace Tests.OnlineExpConvexityCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_weight_height_iff_unit (z : EReal) (hz : z ≠ ⊥) (t : ℝ) :
    z ≤ (t : EReal) ↔ Real.exp (-1*t) ≤ expWeight 1 z :=
  exp_weight_height_iff (by norm_num : (0:ℝ) < 1) hz t

theorem verify_exp_weight_height_iff_finite {a : ℝ} (ha : 0 < a) (r t : ℝ) :
    (r : EReal) ≤ (t : EReal) ↔ Real.exp (-a*t) ≤ expWeight a (r : EReal) :=
  exp_weight_height_iff ha (EReal.coe_ne_bot r) t

theorem verify_exp_concave_epigraph_line {a : ℝ} {V : Set ℝ} {f : ℝ → EReal} (hf : IsExpConcaveOn V a f) :
    Convex ℝ ((V ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f) :=
  @exp_concave_epigraph ℝ _ _ a V f hf

theorem verify_exp_concave_epigraph_plane {a : ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {f : (EuclideanSpace ℝ (Fin 2)) → EReal} (hf : IsExpConcaveOn V a f) :
    Convex ℝ ((V ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f) :=
  @exp_concave_epigraph (EuclideanSpace ℝ (Fin 2)) _ _ a V f hf

theorem verify_exp_concave_finite_line {a : ℝ} {V : Set ℝ} {f : ℝ → EReal} (hf : IsExpConcaveOn V a f) :
    ConvexOn ℝ (V ∩ effectiveDomain f) (fun x => (f x).toReal) :=
  @exp_concave_finite ℝ _ _ a V f hf

theorem verify_exp_concave_finite_plane {a : ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {f : (EuclideanSpace ℝ (Fin 2)) → EReal} (hf : IsExpConcaveOn V a f) :
    ConvexOn ℝ (V ∩ effectiveDomain f) (fun x => (f x).toReal) :=
  @exp_concave_finite (EuclideanSpace ℝ (Fin 2)) _ _ a V f hf

theorem verify_exp_concave_global_line {a : ℝ} {f : ℝ → EReal} (hf : IsExpConcaveOn Set.univ a f) :
    IsConvexExtended f :=
  @exp_concave_global ℝ _ _ a f hf

theorem verify_exp_concave_global_plane {a : ℝ} {f : (EuclideanSpace ℝ (Fin 2)) → EReal} (hf : IsExpConcaveOn Set.univ a f) :
    IsConvexExtended f :=
  @exp_concave_global (EuclideanSpace ℝ (Fin 2)) _ _ a f hf

end Tests.OnlineExpConvexityCanary
