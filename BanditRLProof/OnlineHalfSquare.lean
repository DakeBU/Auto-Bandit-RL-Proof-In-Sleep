import BanditRLProof.OnlineCurvatureSum
import BanditRLProof.OnlineSubgradientAbsolute
import BanditRLProof.OnlineNonsmoothExamples
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Mul

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 4.4–4.5 and Figure 4.1, pp. 36–37.
Example 4.4. The gradient is the identity and the Hessian has the Euclidean quadratic form. Apply the segment criterion. A nonzero vector rules out larger moduli.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem half_square_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    gradient (fun z : E => ‖z‖^2 / 2) = id := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((2:ℝ)⁻¹)
  convert h using 1
  · funext z
    ring
  · ext z
    simp [two_smul]
    ring

theorem half_square_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x d : E) :
    inner ℝ (fderiv ℝ (gradient (fun z : E => ‖z‖^2 / 2)) x d) d = ‖d‖^2 := by
  rw [half_square_gradient,fderiv_id,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]

theorem example_4_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    normCurvature (fun z : E => ‖z‖) (fun z => ((‖z‖^2 / 2 : ℝ) : EReal)) univ 1 := by
  let F := fun z : E => ((‖z‖^2 / 2 : ℝ) : EReal)
  have hf : SourceProper F := ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : effectiveDomain F = univ := by ext; simp [effectiveDomain,F]
  have hv : IsConvexExtended F := by
    rw [convexExtended_iff_toReal F hf.1,hd]
    have h := (convexOn_univ_norm (E := E)).pow (fun x _ => norm_nonneg x) 2
    simpa only [F,EReal.toReal_coe,smul_eq_mul,Pi.pow_apply,div_eq_inv_mul] using
      h.smul (by norm_num : (0:ℝ) ≤ 2⁻¹)
  have hp : normLaw (fun z : E => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  change normCurvature _ F univ 1
  rw [← hd]
  apply theorem_4_3_hessian hp hf hv zero_le_one
  intro x _ y _
  refine ⟨univ,isOpen_univ,subset_univ _,hd.ge,?_,?_⟩
  · simp only [F,EReal.toReal_coe]
    exact ((contDiff_norm_sq ℝ).div_const 2).contDiffOn
  · intro a _
    simp only [F,EReal.toReal_coe,one_mul,half_square_hessian,le_refl]

theorem half_square_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {μ : ℝ}
    (h : normCurvature (fun z : E => ‖z‖) (fun z => ((‖z‖^2 / 2 : ℝ) : EReal)) univ μ) :
    μ ≤ 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hb := (curvature_real_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).mp h
    x (mem_univ _) 0 (mem_univ _) (1/2) (by norm_num) (by norm_num)
  simp only [smul_zero,add_zero,sub_zero,EReal.toReal_coe,norm_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hb
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  linarith only [hb]

end BanditRL.OnlineConvex
