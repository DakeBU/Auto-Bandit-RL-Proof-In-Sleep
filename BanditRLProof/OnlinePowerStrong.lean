import BanditRLProof.OnlinePowerSupport

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 82–84.
Prove strong convexity on the whole space and identify the gradient bound for exponents above one.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineBregman
open scoped ENNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem coord_square_curvature {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (ht : p ≤ 2) :
    normCurvature (coordLp (ι := ι) (ENNReal.ofReal p))
      (fun x => ((coordLp (ENNReal.ofReal p) x ^ 2 / 2 : ℝ) : EReal)) Set.univ (p-1) := by
  let P := coordLp (ι := ι) (ENNReal.ofReal p)
  let f : EuclideanSpace ℝ ι → EReal := fun x => ((P x ^ 2 / 2 : ℝ) : EReal)
  have law : normLaw P := coordinate_norm_law _ (ENNReal.one_le_ofReal.mpr hp)
  have hf : SourceProper f := ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : Set.univ ⊆ effectiveDomain f := fun x _ => EReal.coe_lt_top _
  apply (curvature_real_iff law hf (sub_nonneg.mpr hp) hd (convex_univ)).mpr
  intro x _ y _ a ha hb
  simpa only [f,P,EReal.toReal_coe] using coord_square_chord hp ht x y a ha hb

theorem coord_square_differentiable {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p) (ht : p ≤ 2) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ ι => coordLp (ENNReal.ofReal p) x ^ 2 / 2) := by
  have hp0 : 0 < p := by linarith
  let f := fun x : EuclideanSpace ℝ ι => ∑ i, ‖x i‖ ^ p
  have hf : Differentiable ℝ f := by
    refine Differentiable.fun_sum (A := fun i (x : EuclideanSpace ℝ ι) => ‖x i‖ ^ p) ?_
    intro i _ x
    exact (hasDerivAt_norm_rpow (x i) hp).differentiableAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have he (x : EuclideanSpace ℝ ι) : coordLp (ENNReal.ofReal p) x ^ 2 = f x ^ (2/p) := by
    rw [coordinate_norm_formula _ (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simp only [f,Real.norm_eq_abs]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring_nf
  simp_rw [he]
  intro x
  have hr := (hf x).rpow_const (p := 2 / p) (Or.inr ((one_le_div hp0).mpr ht))
  simpa only [div_eq_mul_inv] using hr.mul_const (2:ℝ)⁻¹

theorem coord_power_gradient {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p) (ht : p ≤ 2)
    (x y : EuclideanSpace ℝ ι) :
    coordLp (ENNReal.ofReal p) y ^ 2 / 2 ≥ coordLp (ENNReal.ofReal p) x ^ 2 / 2 +
      inner ℝ (gradient (fun x : EuclideanSpace ℝ ι => coordLp (ENNReal.ofReal p) x ^ 2 / 2) x) (y-x) +
      (p-1)/2 * coordLp (ENNReal.ofReal p) (x-y) ^ 2 := by
  let P := coordLp (ι := ι) (ENNReal.ofReal p)
  let f := fun x : EuclideanSpace ℝ ι => P x ^ 2 / 2
  have law : normLaw P := coordinate_norm_law _ (ENNReal.one_le_ofReal.mpr hp.le)
  have hd : DifferentiableAt ℝ f x := coord_square_differentiable hp ht x
  have hh := (strong_gap law f Set.univ (p-1) (sub_pos.mpr hp) convex_univ
    (fun u _ v _ a ha hb => coord_square_chord hp.le ht u v a ha hb)).2 y
      (Set.mem_univ _) x (Set.mem_univ _) hd
  rw [divergence_eq_gradient _ _ _ hd] at hh
  have hn : P (x-y) = P (y-x) := by
    rw [← neg_sub y x,← neg_one_smul ℝ,law.2.2.1]
    norm_num
  change f y ≥ f x + inner ℝ (gradient f x) (y-x) + (p-1)/2 * P (x-y) ^ 2
  rw [hn]
  linarith only [hh]

end BanditRL.OnlineConvex
