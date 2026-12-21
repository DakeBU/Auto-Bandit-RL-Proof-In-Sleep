import BanditRLProof.OnlineLeaderStep
import Tests.OnlineStrongAttainment
open Set BanditRL.OnlineLearning.Leader
noncomputable section
namespace Tests.StepCanary

/-- The ordinary assumptions at date zero can hold even when the next objective is unbounded below. -/
theorem no_next :
    let ψ := fun (i : ℕ) (z : ℝ) => if i = 0 then z^2 else z
    let ℓ := fun (_ : ℕ) (_ : ℝ) => (0 : EReal)
    regularOn univ (obj ψ ℓ 0) 2 ∧
      (∀ x : ℝ, ∃ g : ℝ →L[ℝ] ℝ, ∀ z, x^2 + g (z-x) ≤ z^2) ∧
      (0 : ℝ) ∈ choices univ ψ ℓ 0 ∧ (choices univ ψ ℓ 1) = ∅ := by
  intro ψ ℓ
  have h (z) : obj ψ ℓ 0 z = (↑(z^2) : EReal) := by simp [obj,ψ]
  have hs (x : ℝ) : ∃ g : ℝ →L[ℝ] ℝ, ∀ z, x^2 + g (z-x) ≤ z^2 := by
    refine ⟨(2*x) • ContinuousLinearMap.id ℝ ℝ,?_⟩
    intro z
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    nlinarith [sq_nonneg (z-x)]
  refine ⟨⟨by norm_num,?_,?_,?_,?_⟩,hs,⟨mem_univ _,?_⟩,?_⟩
  · intro z _
    simp only [h,EReal.toReal_coe]
  · simp only [h,EReal.toReal_coe]
    exact Tests.AttainCanary.square_strong convex_univ
  · intro r
    simp only [h,EReal.coe_le_coe_iff,mem_univ,true_and]
    exact isClosed_le (continuous_id.pow 2) continuous_const
  · obtain ⟨g,hg⟩ := hs 0
    refine ⟨0,mem_univ _,g,?_⟩
    intro z _
    simpa only [h,EReal.toReal_coe] using hg z
  · intro z _
    rw [h,h,EReal.coe_le_coe_iff]
    simpa using sq_nonneg z
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hz' := hz.2 (z-1) (mem_univ _)
    have he (u) : obj ψ ℓ 1 u = (u : EReal) := by simp [obj,ψ,ℓ]
    rw [he,he,EReal.coe_le_coe_iff] at hz'
    linarith

def penalty (b : ℝ) (i : ℕ) (z : ℝ) : ℝ := if i = 0 then z^2 else 2*z^2 - b*z

def charge (b : ℝ) (_ : ℕ) (z : ℝ) : EReal := ((b-4)*z : ℝ)

theorem paired_plays (b : ℝ) :
    (0 : ℝ) ∈ choices univ (penalty b) (charge b) 0 ∧
    (1 : ℝ) ∈ choices univ (penalty b) (charge b) 1 ∧
    (obj (penalty b) (charge b) 0 0).toReal -
      (obj (penalty b) (charge b) 1 1).toReal + (charge b 0 0).toReal = 2 := by
  have h0 (z) : obj (penalty b) (charge b) 0 z = (↑(z^2) : EReal) := by simp [obj,penalty]
  have h1 (z : ℝ) : obj (penalty b) (charge b) 1 z = (↑(2*z^2-4*z : ℝ) : EReal) := by
    simp only [obj,Finset.sum_range_one,penalty,charge,one_ne_zero,if_false,← EReal.coe_add]
    congr 1
    ring
  refine ⟨⟨mem_univ _,?_⟩,⟨mem_univ _,?_⟩,?_⟩
  · intro z _
    rw [h0,h0,EReal.coe_le_coe_iff]
    simpa using sq_nonneg z
  · intro z _
    rw [h1,h1,EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (z-1)]
  · rw [h0,h1]
    simp only [charge,EReal.toReal_coe]
    ring

theorem paired_curvature :
    StrongConvexOn univ 2 (fun z : ℝ => penalty 2 0 z + (charge 2 0 z).toReal) ∧
    StrongConvexOn univ 4 (fun z : ℝ => penalty 0 1 z + (charge 0 0 z).toReal) ∧
    IsMinOn (fun z => penalty 0 1 z - penalty 0 0 z) univ 0 := by
  refine ⟨⟨convex_univ,?_⟩,⟨convex_univ,?_⟩,?_⟩
  · intro x _ y _ a b _ _ hab
    have hb : b = 1-a := by linarith
    simp only [penalty,charge,EReal.toReal_coe,if_true,hb,Real.norm_eq_abs,sq_abs,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x _ y _ a b _ _ hab
    have hb : b = 1-a := by linarith
    simp only [penalty,charge,EReal.toReal_coe,one_ne_zero,if_false,hb,Real.norm_eq_abs,sq_abs,
      smul_eq_mul]
    exact le_of_eq (by ring)
  · intro z _
    simp [penalty]
    nlinarith [sq_nonneg z]

/-- The two correction points give different answers even when both leaders exist. -/
theorem wrong_point :
    (2:ℝ) = (-2:ℝ)^2/(2*2) + (penalty 2 0 1 - penalty 2 1 1) ∧
    (-2:ℝ)^2/(2*2) + (penalty 2 0 0 - penalty 2 1 0) < 2 ∧
    (2:ℝ) = (-4:ℝ)^2/(2*4) + (penalty 0 0 0 - penalty 0 1 0) ∧
    (-4:ℝ)^2/(2*4) + (penalty 0 0 1 - penalty 0 1 1) < 2 := by
  norm_num [penalty]

end Tests.StepCanary
