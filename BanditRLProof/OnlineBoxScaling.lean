import BanditRLProof.OnlineBoxRegret

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
Formalize both versions of Definition 4.33 and verify coordinatewise scale invariance on a fixed external sequence of feedback vectors.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

def CoordinateScaleFree {ι : Type*} [Fintype ι]
    (F : (ℕ → EuclideanSpace ℝ ι) → ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ (c : ι → ℝ), (∀ i, 0 < c i) → ∀ (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ),
    F (fun j => WithLp.toLp 2 fun i => c i * g j i) t = F g t

def CommonScaleFree {ι : Type*} [Fintype ι]
    (F : (ℕ → EuclideanSpace ℝ ι) → ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ),
    F (fun j => c • g j) t = F g t

theorem scaled_axis_product (a b : ℝ) (r : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (t : ℕ) :
    axisRate a b (fun j => c * r j) t * (c * r t) = axisRate a b r t * r t := by
  have he : (∑ j ∈ range (t+1), (c * r j)^2) = c^2 * ∑ j ∈ range (t+1), (r j)^2 := by
    simp only [mul_pow,Finset.mul_sum]
  rw [axisRate,axisRate,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  rw [show 2 * (c * Real.sqrt (∑ j ∈ range (t+1), (r j)^2)) =
      c * (2 * Real.sqrt (∑ j ∈ range (t+1), (r j)^2)) by ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring_nf
  field_simp

theorem box_coordinate_scale_free {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) :
    CoordinateScaleFree (boxPath a b x₁) := by
  intro c hc g t
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i
    rw [algorithm_4_1_step,algorithm_4_1_step,ih]
    simp only [mul_eq_zero,(hc i).ne',false_or]
    rw [scaled_axis_product (a i) (b i) (fun j => g j i) (c i) (hc i)]

theorem common_scale_of_coordinate {ι : Type*} [Fintype ι]
    (F : (ℕ → EuclideanSpace ℝ ι) → ℕ → EuclideanSpace ℝ ι) (h : CoordinateScaleFree F) :
    CommonScaleFree F := by
  intro c hc g t
  exact h (fun _ => c) (fun _ => hc) g t

end BanditRL.OnlineAdaGrad
