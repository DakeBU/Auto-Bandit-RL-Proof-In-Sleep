import BanditRLProof.OnlineExpHessian

namespace Tests.OnlineExpHessianCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_concave_chords_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    (hf : IsExpConcaveOn V a (fun z => (f z : EReal))) {x z : E} (hx : x ∈ V) (hz : z ∈ V) :
    a * (weightSlope f x z (1/2))^2 ≤ weightBend f x z (1/2) :=
  (exp_concave_chords hV ha hd hg (F := (fun z => (f z : EReal))) (fun _ => EReal.coe_ne_bot _) (fun _ _ => rfl)).1 hf x hx z hz _ (by constructor <;> norm_num)

theorem verify_exp_concave_chords_global {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    (h : ∀ x z t, a * (weightSlope f x z t)^2 ≤ weightBend f x z t) :
    IsExpConcaveOn V a (fun z => (f z : EReal)) :=
  (exp_concave_chords hV ha hd hg (F := (fun z => (f z : EReal))) (fun _ => EReal.coe_ne_bot _) (fun _ _ => rfl)).2 fun x _ z _ t _ => h x z t

theorem verify_exp_concave_of_hessian_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    (hh : ∀ z ∈ V, ∀ u : E, a * (inner ℝ (gradient f z) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient f) z u) u) :
    IsExpConcaveOn V a (fun z => (f z : EReal)) :=
  exp_concave_of_hessian hV ha hd hg (fun _ => EReal.coe_ne_bot _) (fun _ _ => rfl) hh

theorem verify_exp_concave_of_hessian_score {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    {J : E → EReal} (hb : ∀ z, J z ≠ ⊥) (he : ∀ z ∈ V, J z = (f z : EReal))
    (hh : ∀ z ∈ V, ∀ u : E, a * (inner ℝ (gradient f z) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient f) z u) u) :
    ConcaveOn ℝ V (fun z => expWeight a (J z)) :=
  (exp_concave_of_hessian hV ha hd hg hb he hh).2.2

theorem verify_square_loss_gradient_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) : gradient (fun z : E => ‖z - y‖^2) y = 0 := by
  rw [(square_loss_gradient y y).gradient,sub_self,smul_zero]

theorem verify_square_loss_gradient_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) : Differentiable ℝ (fun z : E => ‖z - y‖^2) :=
  fun x => (square_loss_gradient y x).differentiableAt

theorem verify_square_loss_hessian_action {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y x u : E) :
    fderiv ℝ (gradient (fun z : E => ‖z - y‖^2)) x u = (2:ℝ) • u := by
  rw [(square_loss_hessian y x).fderiv,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]

theorem verify_square_loss_hessian_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) :
    Differentiable ℝ (gradient (fun z : E => ‖z - y‖^2)) :=
  fun x => (square_loss_hessian y x).differentiableAt

end Tests.OnlineExpHessianCanary
