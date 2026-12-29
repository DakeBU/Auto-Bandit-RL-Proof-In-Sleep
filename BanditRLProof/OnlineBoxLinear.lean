import BanditRLProof.OnlineBoxProjection

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
Use the sharp schedule of Theorem 4.14 on each interval. Split the linearized comparison into the resulting coordinate costs and sum their bounds.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem axis_linear_support (r x : ℝ) :
    r ∈ SourceSubdifferential (fun z : ℝ => ((r * z : ℝ) : EReal)) x := by
  intro y
  change ((r * x : ℝ) : EReal) + (((y-x) * r : ℝ) : EReal) ≤ (↑(r*y) : EReal)
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

theorem axis_linear_regret (a b : ℝ) (hab : a ≤ b) (r : ℕ → ℝ) (x : ℝ) (z : ℕ → ℝ)
    (hx : x ∈ Icc a b) (hz : z 0 = x) (hs : ∀ t, z (t+1) =
      if r t = 0 then z t else max (min (z t - axisRate a b r t * r t) b) a)
    (u : ℝ) (hu : u ∈ Icc a b) (T : ℕ) :
    (∑ t ∈ range T, r t * (z t - u)) ≤
      Real.sqrt 2 * (b-a) * Real.sqrt (∑ t ∈ range T, (r t)^2) := by
  let V := axisDomain a b hab
  let f := fun j z => ((r j * z : ℝ) : EReal)
  let p : SupportPolicy (E := ℝ) := fun j _ _ _ => r j
  have hc (t : ℕ) (_ : t < T) : IsConvexExtended (f t) := by
    apply (convexExtended_coe_iff (fun v : ℝ => r t * v)).mpr
    refine ⟨convex_univ,?_⟩
    intro y _ w _ v q _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hd (t : ℕ) (_ : t < T) : OnlineSubgradientDescent.SubdifferentiableOn V (f t) :=
    ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,fun y _ => ⟨r t,axis_linear_support _ y⟩⟩
  have hl : OnlineAdaptiveOSD.LegalFeedback V (Real.sqrt 2 / 2) (b-a) f x p T :=
    fun t _ => axis_linear_support (r t) _
  have hw (y : ℝ) (hy : y ∈ V.carrier) (w : ℝ) (hw : w ∈ V.carrier) :
      ‖y-w‖ ≤ b-a := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hy.1,hy.2,hw.1,hw.2]
  have h := OnlineAdaptiveOSD.source_theorem4_14 V (b-a) (sub_nonneg.mpr hab) f x p hx
    T hc hd hl hw u hu
  rw [show OnlineAdaptiveOSD.energy V (Real.sqrt 2 / 2) (b-a) f x p T = _ from
    axis_energy a b hab r x T,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [mul_assoc,mul_left_comm]
  refine le_trans (le_of_eq ?_) h
  unfold OnlineAdaptiveOSD.regret
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [axis_path_eq a b hab r x z hz hs t,mul_sub]
  simp only [f,p,V,EReal.toReal_coe]

theorem box_linear_split {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι) (T : ℕ) :
    (∑ t ∈ range T, inner ℝ (g t) (boxPath a b x₁ g t - u)) =
      ∑ i, ∑ t ∈ range T, g t i * (boxPath a b x₁ g t i - u i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ =>
    RCLike.inner_apply' (g t i) ((boxPath a b x₁ g t - u) i)

theorem box_linear_regret {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i)) (T : ℕ) :
    (∑ t ∈ range T, inner ℝ (g t) (boxPath a b x₁ g t - u)) ≤
      Real.sqrt 2 * ∑ i, (b i - a i) * Real.sqrt (∑ t ∈ range T, (g t i)^2) := by
  rw [box_linear_split,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact axis_linear_regret _ _ ((hx i).1.trans (hx i).2)
    (fun j => g j i) (x₁ i) (fun t => boxPath a b x₁ g t i) (hx i) rfl
    (fun t => algorithm_4_1_step a b x₁ g t i) (u i) (hu i) T

end BanditRL.OnlineAdaGrad
