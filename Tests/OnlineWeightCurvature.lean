import BanditRLProof.OnlineWeightCurvature

namespace Tests.OnlineWeightCurvatureCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_weight_rate_deriv_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 0)) :
    DifferentiableAt ℝ (fun t => Real.exp (-a * f (weightPath x y t))) 0 :=
  (weight_rate_deriv a hd).differentiableAt

theorem verify_weight_rate_deriv_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 1)) :
    ContinuousAt (fun t => Real.exp (-a * f (weightPath x y t))) 1 :=
  (weight_rate_deriv a hd).continuousAt

theorem verify_weight_second_deriv_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 0))
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y 0)) :
    DifferentiableAt ℝ (weightRate a f x y) 0 :=
  (weight_second_deriv a hd hg).differentiableAt

theorem verify_weight_second_deriv_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 1))
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y 1)) :
    ContinuousAt (weightRate a f x y) 1 :=
  (weight_second_deriv a hd hg).continuousAt

theorem verify_concave_on_unit_iff_midpoint {g p q : ℝ → ℝ}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (p t) t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p (q t) t)
    (h : ConcaveOn ℝ (Icc (0:ℝ) 1) g) : q (1/2) ≤ 0 :=
  (concave_on_unit_iff hp hq).1 h _ (by constructor <;> norm_num)

theorem verify_concave_on_unit_iff_flat {g p q : ℝ → ℝ}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (p t) t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p (q t) t)
    (h : ∀ t, q t = 0) : ConcaveOn ℝ (Icc (0:ℝ) 1) g :=
  (concave_on_unit_iff hp hq).2 fun t _ => (h t).le

theorem verify_weight_path_criterion_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    (hf : ConcaveOn ℝ V (fun z => Real.exp (-a * f z))) {x z : E} (hx : x ∈ V) (hz : z ∈ V) :
    a * (weightSlope f x z (1/2))^2 ≤ weightBend f x z (1/2) :=
  (weight_path_criterion hV ha hd hg).1 hf x hx z hz _ (by constructor <;> norm_num)

theorem verify_weight_path_criterion_global {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    (h : ∀ x z t, a * (weightSlope f x z t)^2 ≤ weightBend f x z t) :
    ConcaveOn ℝ V (fun z => Real.exp (-a * f z)) :=
  (weight_path_criterion hV ha hd hg).2 fun x _ z _ t _ => h x z t

end Tests.OnlineWeightCurvatureCanary
