/-
Orabona, arXiv:1912.13213v10, equation (A.1), the upper half of Theorem
A.6 and Lemma 13.6. Nonnegative branch only. The exact supremum is
attained also for y = 0, where its value is -β.
-/
import BanditRLProof.OnlineFenchel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped NNReal
namespace BanditRL.OnlineConvex
noncomputable section

/-- Nonnegative Lambert function. The solution set is a singleton by the next lemma. -/
def lambertW (x : ℝ≥0) : ℝ≥0 :=
  sInf {w : ℝ≥0 | (w : ℝ) * Real.exp w = (x : ℝ)}

/-- Existence and uniqueness for the nonnegative inverse in (A.1). -/
theorem lambertW_spec (x : ℝ≥0) :
    (lambertW x : ℝ) * Real.exp (lambertW x) = (x : ℝ) ∧
    ∀ w : ℝ≥0, (w : ℝ) * Real.exp w = (x : ℝ) → w = lambertW x := by
  let F : ℝ → ℝ := fun t => t * Real.exp t
  have hmono : StrictMonoOn F (Set.Ici (0 : ℝ)) := by
    intro r hr s hs hrs
    exact mul_lt_mul_of_pos_right hrs (Real.exp_pos r) |>.trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrs.le) hs)
  have hcont : Continuous F := continuous_id.mul Real.continuous_exp
  have hx : (x : ℝ) ∈ Set.Icc (F 0) (F x) := by
    constructor
    · simp [F]
    · exact le_mul_of_one_le_right x.property (Real.one_le_exp x.property)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc x.property hcont.continuousOn hx
  let v : ℝ≥0 := ⟨z, hz.1⟩
  have uniq (w : ℝ≥0) (hw : (w : ℝ) * Real.exp w = (x : ℝ)) : w = v :=
    NNReal.eq (hmono.injOn w.property hz.1 (hw.trans he.symm))
  have single : {w : ℝ≥0 | (w : ℝ) * Real.exp w = (x : ℝ)} = {v} := by
    ext w
    exact ⟨fun hw => uniq w hw, fun hw => by
      rw [Set.mem_singleton_iff] at hw
      subst w
      exact he⟩
  have hv : lambertW x = v := by rw [lambertW, single]; simp
  rw [hv]
  exact ⟨he, uniq⟩

/-- Upper estimate in Theorem A.6, directly from the equation and exp(-w) ≥ 1-w. -/
theorem lambertW_le_log (x : ℝ≥0) :
    (lambertW x : ℝ) ≤ Real.log (1 + (x : ℝ)) := by
  let w : ℝ := lambertW x
  have he : w * Real.exp w = (x : ℝ) := (lambertW_spec x).1
  apply (Real.le_log_iff_exp_le (by positivity : 0 < 1 + (x : ℝ))).mpr
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  change Real.exp w ≤ _
  linarith

/-- The stationary point gives a global maximum by the tangent inequality for exp. -/
private theorem exp_square_support (α β q x : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    x * (β * Real.exp (q ^ 2 / (2 * α)) * q / α) - β * Real.exp (x ^ 2 / (2 * α)) ≤
    q * (β * Real.exp (q ^ 2 / (2 * α)) * q / α) - β * Real.exp (q ^ 2 / (2 * α)) := by
  let u := q ^ 2 / (2 * α)
  let v := x ^ 2 / (2 * α)
  have hc : 0 < β * Real.exp u := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) hc.le
  rw [mul_assoc β (Real.exp u) (Real.exp (v - u)), ← Real.exp_add,
    add_sub_cancel] at h
  have hsq : (x - q) * q / α ≤ v - u := by
    unfold u v
    field_simp
    nlinarith [sq_nonneg (x - q)]
  change x * (β * Real.exp u * q / α) - β * Real.exp v ≤
    q * (β * Real.exp u * q / α) - β * Real.exp u
  have hlin := mul_le_mul_of_nonneg_left hsq hc.le
  simp only [div_eq_mul_inv] at hlin ⊢
  linarith

private theorem exp_square_exact (α β y w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hw : w * Real.exp w = α * y ^ 2 / β ^ 2) :
    fenchelConjugate (fun x : ℝ => ((β * Real.exp (x ^ 2 / (2 * α)) : ℝ) : EReal)) y =
      ((|y| * Real.sqrt (α * w) - β * Real.exp (w / 2) : ℝ) : EReal) := by
  let q := α * y / (β * Real.exp (w / 2))
  have hexp : Real.exp (w / 2) ^ 2 = Real.exp w := by
    rw [sq, ← Real.exp_add, add_halves]
  have hq : q ^ 2 = α * w := by
    unfold q
    rw [div_pow, mul_pow β, hexp]
    have hwe := (eq_div_iff (by positivity : β ^ 2 ≠ 0)).mp hw
    field_simp
    linear_combination -hwe
  have harg : q ^ 2 / (2 * α) = w / 2 := by rw [hq]; field_simp
  have hstat : β * Real.exp (q ^ 2 / (2 * α)) * q / α = y := by
    rw [harg]
    unfold q
    field_simp
  have hprod : q * y = |y| * Real.sqrt (α * w) := by
    have hnonneg : 0 ≤ q * y := by
      unfold q
      rw [div_mul_eq_mul_div, mul_assoc, ← sq]
      positivity
    rw [← hq, Real.sqrt_sq_eq_abs, ← abs_mul, mul_comm y q, abs_of_nonneg hnonneg]
  have hit : inner ℝ y q - β * Real.exp (q ^ 2 / (2 * α)) =
      |y| * Real.sqrt (α * w) - β * Real.exp (w / 2) := by
    change q * y - _ = _
    rw [hprod, harg]
  rw [← hit, EReal.coe_sub]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hs := exp_square_support α β q x hα hβ
    rw [hstat] at hs
    exact hs
  · exact le_iSup (fun x => (inner ℝ y x : EReal) -
      ((β * Real.exp (x ^ 2 / (2 * α)) : ℝ) : EReal)) q

/-- Lemma 13.6. Exact value and all three upper estimates, retaining -β at zero. -/
theorem exp_square_conjugate (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (y : ℝ) :
    let w : ℝ := lambertW (α * y ^ 2 / β ^ 2).toNNReal
    fenchelConjugate (fun x : ℝ => ((β * Real.exp (x ^ 2 / (2 * α)) : ℝ) : EReal)) y =
      ((|y| * Real.sqrt (α * w) - β * Real.exp (w / 2) : ℝ) : EReal) ∧
    |y| * Real.sqrt (α * w) - β * Real.exp (w / 2) ≤ |y| * Real.sqrt (α * w) - β ∧
    |y| * Real.sqrt (α * w) - β ≤
      |y| * Real.sqrt (α * Real.log (1 + α * y ^ 2 / β ^ 2)) - β ∧
    |y| * Real.sqrt (α * Real.log (1 + α * y ^ 2 / β ^ 2)) - β ≤
      |y| * Real.sqrt (2 * α * Real.log (1 + Real.sqrt α * |y| / β)) - β := by
  let t := α * y ^ 2 / β ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  let v := t.toNNReal
  have hv : (v : ℝ) = t := Real.coe_toNNReal _ ht
  let w : ℝ := lambertW v
  have hw : 0 ≤ w := (lambertW v).property
  have he : w * Real.exp w = t := (lambertW_spec v).1.trans hv
  refine ⟨exp_square_exact α β y w hα hβ he, ?_, ?_, ?_⟩
  · exact sub_le_sub_left (le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (div_nonneg hw (by norm_num)))) _
  · have hl := lambertW_le_log v
    rw [hv] at hl
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl hα.le)) (abs_nonneg y)) le_rfl
  · let s := Real.sqrt α * |y| / β
    have hs : 0 ≤ s := by unfold s; positivity
    have hs2 : s ^ 2 = t := by
      unfold s t
      rw [div_pow, mul_pow, Real.sq_sqrt hα.le, sq_abs]
    have hlog := Real.log_le_log (show 0 < 1 + t by positivity)
      (show 1 + t ≤ (1 + s) ^ 2 by nlinarith)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hfinal : α * Real.log (1 + t) ≤ 2 * α * Real.log (1 + s) := by
      linarith [mul_le_mul_of_nonneg_left hlog hα.le]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfinal) (abs_nonneg y)) le_rfl

end
end BanditRL.OnlineConvex
