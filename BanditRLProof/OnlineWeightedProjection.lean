import BanditRLProof.OnlineQuadraticTransfer

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Algorithm 7.5 and Equation (7.9), with the bound from p. 119.
Complete the weighted square and identify the entire minimizing set by projection.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineKTRate BanditRL.OnlineGradientDescent

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def quadCenter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) : E :=
  (∑ j ∈ range i, μ j)⁻¹ • (∑ j ∈ range i, (μ j • x j - vec (g j)))

theorem quad_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (z : E) :
    ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range i, μ j) / 2 * ‖z‖^2 -
        inner ℝ (∑ j ∈ range i, (μ j • x j - vec (g j))) z +
        ∑ j ∈ range i, μ j / 2 * ‖x j‖^2 := by
  rw [sum_inner,Finset.sum_div,Finset.sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_comm z (x j)]
  simp only [vec,InnerProductSpace.toDual_symm_apply]
  ring

theorem quad_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ)
    (hp : 0 < ∑ j ∈ range i, μ j) (z : E) :
    let c := quadCenter μ x g i
    ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2) =
      (∑ j ∈ range i, μ j) / 2 * (‖c-z‖^2 - ‖c‖^2) +
        ∑ j ∈ range i, μ j / 2 * ‖x j‖^2 := by
  intro c
  rw [quad_expand,norm_sub_sq_real]
  have he : (∑ j ∈ range i, μ j) * inner ℝ c z =
      inner ℝ (∑ j ∈ range i, (μ j • x j - vec (g j))) z := by
    unfold c quadCenter
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  linarith

theorem quad_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ)
    (hp : 0 < ∑ j ∈ range i, μ j) (z y : E) :
    obj 0 (quadLoss μ x g) i z ≤ obj 0 (quadLoss μ x g) i y ↔
      ‖quadCenter μ x g i-z‖ ≤ ‖quadCenter μ x g i-y‖ := by
  rw [quad_objective,quad_objective,EReal.coe_le_coe_iff,
    quad_square μ x g i hp z,quad_square μ x g i hp y]
  simp only [Pi.zero_apply,zero_add]
  rw [add_le_add_iff_right,mul_le_mul_iff_right₀ (half_pos hp),
    sub_le_sub_iff_right,sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem equation_7_9 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain E) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ)
    (hp : 0 < ∑ j ∈ range i, μ j) :
    choices V.carrier 0 (quadLoss μ x g) i = {project V (quadCenter μ x g i)} := by
  ext z
  rw [mem_singleton_iff,← nearest_iff]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun _ => quad_order μ x g i hp z y

end BanditRL.OnlineLearning.Leader
