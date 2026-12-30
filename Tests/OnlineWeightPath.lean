import BanditRLProof.OnlineWeightPath

namespace Tests.OnlineWeightPathCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_weight_path_mem_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {x y : E} (hx : x ∈ V) (hy : y ∈ V) :
    weightPath x y 0 ∈ V := weight_path_mem hV hx hy (left_mem_Icc.mpr zero_le_one)

theorem verify_weight_path_mem_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {x y : E} (hx : x ∈ V) (hy : y ∈ V) :
    weightPath y x (1/2) ∈ V := weight_path_mem hV hy hx (by constructor <;> norm_num)

theorem verify_concave_on_paths_forward {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) (g : E → ℝ) (h : ConcaveOn ℝ V g)
    {x : E} (hx : x ∈ V) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (g ∘ weightPath x x) :=
  (concave_on_paths hV g).1 h x hx x hx

theorem verify_concave_on_paths_reverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g : E → ℝ)
    (h : ∀ x y, ConcaveOn ℝ (Icc (0:ℝ) 1) (g ∘ weightPath x y)) :
    ConcaveOn ℝ Set.univ g :=
  (concave_on_paths convex_univ g).2 fun x _ y _ => h x y

theorem verify_weight_slope_deriv_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 0)) :
    DifferentiableAt ℝ (f ∘ weightPath x y) 0 :=
  (weight_slope_deriv hd).differentiableAt

theorem verify_weight_slope_deriv_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ f (weightPath x y 1)) :
    ContinuousAt (f ∘ weightPath x y) 1 :=
  (weight_slope_deriv hd).continuousAt

theorem verify_weight_bend_deriv_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E}
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y 0)) :
    DifferentiableAt ℝ (weightSlope f x y) 0 :=
  (weight_bend_deriv hg).differentiableAt

theorem verify_weight_bend_deriv_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E}
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y 1)) :
    ContinuousAt (weightSlope f x y) 1 :=
  (weight_bend_deriv hg).continuousAt

end Tests.OnlineWeightPathCanary
