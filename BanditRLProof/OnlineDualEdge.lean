import BanditRLProof.OnlineDualCarrier
import BanditRLProof.OnlineStrongMonotonicity

/-!
Orabona, arXiv 1912.13213v10, Separate domain test for Theorem 6.26, pp. 73–74. The conjugate is smooth.
Two supported points have an unsupported midpoint, although the objective is closed.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

open SupportCarrierExample

/-- An extended half square on a closed half-plane with a continuous convex perturbation on that domain. -/
def edgeCost (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if 0 ≤ z 1 then ((‖z‖^2 / 2 + max (|z 0| - 1) (-Real.sqrt (z 1)) : ℝ) : EReal) else ⊤

theorem edge_geometry :
    SourceProper edgeCost ∧ SourceClosed edgeCost ∧ IsConvexExtended edgeCost ∧
      quadraticSupports (fun x => ‖x‖) edgeCost 1 := by
  let m := fun x : Plane => max (|x 0| - 1) (-Real.sqrt (x 1))
  let h := fun x : Plane => ‖x‖^2 / 2 + m x
  have onH (x : Plane) (hx : x ∈ halfPlane) : edgeCost x = (h x : EReal) :=
    if_pos (show 0 ≤ x 1 from hx)
  have hd : effectiveDomain edgeCost = halfPlane := by
    ext x
    by_cases hx : 0 ≤ x 1
    · exact iff_of_true ((onH x hx).trans_lt (EReal.coe_lt_top _)) hx
    · simp [effectiveDomain,edgeCost,halfPlane,hx]
  have hf : SourceProper edgeCost := by
    refine ⟨?_,0,h 0,onH _ (show 0 ≤ (0 : Plane) 1 by simp)⟩
    intro x
    unfold edgeCost
    split <;> simp
  have hc : SourceClosed edgeCost := by
    intro r
    have he : {x | edgeCost x ≤ (r:EReal)} = {x : Plane | 0 ≤ x 1} ∩ {x | h x ≤ r} := by
      ext x
      by_cases hx : 0 ≤ x 1
      · simp [onH x hx,hx]
      · simp [edgeCost,hx]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (show Continuous h by unfold h m; fun_prop) continuous_const
  have hK : Convex ℝ halfPlane := by
    intro x hx y hy a b ha hb _
    exact show 0 ≤ a * x 1 + b * y 1 from
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hJ (x : Plane) (hx : x ∈ halfPlane) (y : Plane) (hy : y ∈ halfPlane)
      (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      edgeCost (a • x + (1-a) • y) ≤ (a:EReal) * edgeCost x + ((1-a:ℝ):EReal) * edgeCost y -
        (((1:ℝ)/2 * a * (1-a) * ‖x-y‖^2 : ℝ) : EReal) := by
    have hb := sub_nonneg.mpr ha'.le
    have hz := hK hx hy ha.le hb (by ring)
    have left : |a * x 0 + (1-a) * y 0| - 1 ≤ a * m x + (1-a) * m y := by
      have hxy := abs_add_le (a * x 0) ((1-a) * y 0)
      rw [abs_mul,abs_of_nonneg ha.le,abs_mul,abs_of_nonneg hb] at hxy
      have h₁ : |x 0| - 1 ≤ m x := le_max_left _ _
      have h₂ : |y 0| - 1 ≤ m y := le_max_left _ _
      linarith only [hxy,mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb]
    have right : -Real.sqrt (a * x 1 + (1-a) * y 1) ≤ a * m x + (1-a) * m y := by
      have sq : a * Real.sqrt (x 1) + (1-a) * Real.sqrt (y 1) ≤
          Real.sqrt (a * x 1 + (1-a) * y 1) := by
        apply Real.le_sqrt_of_sq_le
        have hs := mul_nonneg (mul_nonneg ha.le hb)
          (sq_nonneg (Real.sqrt (x 1) - Real.sqrt (y 1)))
        have ex := Real.sq_sqrt (show 0 ≤ x 1 from hx)
        have ey := Real.sq_sqrt (show 0 ≤ y 1 from hy)
        linarith only [hs,congrArg (fun t => a*t) ex,congrArg (fun t => (1-a)*t) ey]
      have h₁ : -Real.sqrt (x 1) ≤ m x := le_max_right _ _
      have h₂ : -Real.sqrt (y 1) ≤ m y := le_max_right _ _
      linarith only [sq,mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb]
    have hmax : m (a • x + (1-a) • y) ≤ a * m x + (1-a) * m y := max_le left right
    rw [onH _ hz,onH _ hx,onH _ hy,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,
      ← EReal.coe_sub,EReal.coe_le_coe_iff]
    unfold h
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.le,
      abs_of_nonneg hb,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real]
    linarith only [hmax]
  have hv : IsConvexExtended edgeCost := by
    apply (theorem_2_4 _ hf.1 (hd.symm ▸ hK)).mpr
    rw [hd]
    intro x hx y hy a ha ha'
    apply (hJ x hx y hy a ha ha').trans
    rw [onH _ hx,onH _ hy,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    exact sub_le_self _ (by have : 0 < 1-a := sub_pos.mpr ha'; positivity)
  refine ⟨hf,hc,hv,?_⟩
  intro x u hu y
  have hx : x ∈ halfPlane := hd ▸ subgradient_point_finite edgeCost hf x u hu
  by_cases hy : y ∈ halfPlane
  · have hp : normLaw (fun z : Plane => ‖z‖) :=
      ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
    have growth := carrier_growth hp hf zero_le_one hK hd.ge hJ hx (innerₗ Plane u)
      (fun w _ => hu w) hy
    rw [onH _ hx,onH _ hy,EReal.toReal_coe,EReal.toReal_coe] at growth
    rw [onH _ hx,onH _ hy,← EReal.coe_add,EReal.coe_le_coe_iff,← add_assoc]
    exact growth
  · rw [show edgeCost y = ⊤ from if_neg (show ¬0 ≤ y 1 from hy)]
    exact le_top

theorem edge_counterexample :
  let E := EuclideanSpace ℝ (Fin 2)
  let p := fun x : E => ‖x‖
  let V := {x | (SourceSubdifferential edgeCost x).Nonempty}
  SourceProper edgeCost ∧ SourceClosed edgeCost ∧ IsConvexExtended edgeCost ∧
  quadraticSupports p edgeCost 1 ∧ smoothConjugate p edgeCost 1 ∧
  (∃ x : E, x ∈ V ∧ -x ∈ V) ∧ (0 : E) ∉ V ∧ ¬ Convex ℝ V ∧
  ¬ supportCurvature p edgeCost 1 := by
  intro E p V
  have hp : normLaw p :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  obtain ⟨hf,hcl,hv,hq⟩ := edge_geometry
  have pair (x z : Plane) : inner ℝ x z = x 0 * z 0 + x 1 * z 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (RCLike.inner_apply' (x 0) (z 0)) (RCLike.inner_apply' (x 1) (z 1))
  have endpoint (x : Plane) (hx : |x 0| = 1) (hy : x 1 = 0) : x ∈ V := by
    have norm : ‖x‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,← sq_abs (x 0),hx,hy]
      norm_num
    have cost : edgeCost x = ((1/2 : ℝ):EReal) := by
      rw [edgeCost,if_pos hy.ge,norm,hx,hy]
      norm_num
    refine ⟨(2:ℝ) • x,?_⟩
    intro z
    rw [cost,edgeCost]
    split
    · rw [← EReal.coe_add,EReal.coe_le_coe_iff,real_inner_smul_left,inner_sub_right,
        real_inner_self_eq_norm_sq,norm]
      have h₁ : inner ℝ x z ≤ |z 0| := by
        rw [pair,hy,zero_mul,add_zero]
        exact (le_abs_self _).trans (by rw [abs_mul,hx,one_mul])
      have h₂ := sq_nonneg ‖x-z‖
      rw [norm_sub_sq_real,norm] at h₂
      linarith only [h₁,h₂,le_max_left (|z 0|-1) (-Real.sqrt (z 1))]
    · exact le_top
  have hx := endpoint rightPoint (by norm_num [rightPoint]) (by norm_num [rightPoint])
  have hy := endpoint (-rightPoint) (by norm_num [rightPoint]) (by norm_num [rightPoint])
  have no : (0 : E) ∉ V := by
    rintro ⟨g,hg⟩
    let t := 1 / (|g 1| + 1)
    have ht : 0 < t := by unfold t; positivity
    have he : t * (|g 1| + 1) = 1 := one_div_mul_cancel (by positivity)
    have ht' : t ≤ 1 := by linarith [mul_nonneg ht.le (abs_nonneg (g 1))]
    let z : Plane := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
      (fun i => if i = 0 then 0 else t^2)
    have hz : z 0 = 0 := by simp [z]
    have hz' : z 1 = t^2 := by simp [z]
    have zero : edgeCost 0 = (0 : EReal) := by norm_num [edgeCost]
    have h := hq 0 g hg z
    rw [zero,zero_add,sub_zero,edgeCost,if_pos (hz'.symm ▸ sq_nonneg t),EReal.coe_le_coe_iff,
        pair,hz,hz',Real.sqrt_sq ht.le,abs_zero,zero_sub,max_eq_right (neg_le_neg ht')] at h
    have hl : 0 < t * (1 + g 1 * t) := by
      apply mul_pos ht
      linarith only [ht,he,mul_le_mul_of_nonneg_right (neg_abs_le (g 1)) ht.le]
    linarith only [hl,h]
  have nc : ¬ Convex ℝ V := by
    intro hc
    have h := hc hx hy (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    exact no (by simpa using h)
  have smooth := (dual_regularity hp edgeCost 1 hf hcl hv zero_lt_one ⟨rightPoint,hx⟩ hq).1
  exact ⟨hf,hcl,hv,hq,smooth,⟨rightPoint,hx,hy⟩,no,nc,fun h => nc h.1⟩

end BanditRL.OnlineConvex
