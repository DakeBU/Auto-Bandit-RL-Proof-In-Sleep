import BanditRLProof.OnlineGradientDescent
import BanditRLProof.OnlineLearningRegret

/-!
Orabona, arXiv:1912.13213v10.
Example 12.9 and Remark 12.6. The fourth linear surrogate on the ray and a separate branch-dependent norm identity.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineGradientDescent
noncomputable section
namespace BanditRL.OnlineExperts

section
def rayDomain : Domain ℝ :=
  ⟨Set.Ici 0, Set.nonempty_Ici, isClosed_Ici, convex_Ici 0⟩

def rayGap (z : ℝ) := |z - project rayDomain z|

def rayNormal (z : ℝ) : ℝ := if z < 0 then -1 else 0

def raySlope (z g : ℝ) := if z < 0 then min g 0 else g

def adjusted (z g x : ℝ) :=
  let δ := project rayDomain z - z
  g * x + if g * δ ≤ 0 then 0 else (g * (δ / |δ|)) * (rayNormal z * x)
end

section
/-- Example 12.9 uses the same projection as projected online gradient descent. -/
theorem ray_project (z : ℝ) : project rayDomain z = max z 0 := by
  apply project_eq_of_variational _ _ _ (le_max_right z 0)
  intro w hw
  change 0 ≤ w at hw
  change (w - max z 0) * (z - max z 0) ≤ 0
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hw hz
  · simp [max_eq_left hz]

theorem gap_eq (z : ℝ) : rayGap z = max (-z) 0 := by
  unfold rayGap
  rw [ray_project]
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz, sub_zero, abs_of_nonpos hz, max_eq_left (neg_nonneg.mpr hz)]
  · rw [max_eq_left hz, sub_self, abs_zero, max_eq_right (neg_nonpos.mpr hz)]

theorem ray_support (z x : ℝ) :
    rayGap z + rayNormal z * (x-z) ≤ rayGap x := by
  rw [gap_eq, gap_eq]
  by_cases hz : z < 0
  · rw [rayNormal, if_pos hz, max_eq_left (neg_nonneg.mpr hz.le)]
    linarith [le_max_left (-x) (0:ℝ)]
  · rw [rayNormal, if_neg hz, max_eq_right (neg_nonpos.mpr (not_lt.mp hz)), zero_mul, add_zero]
    exact le_max_right _ _

/-- The fourth surrogate keeps the slope at the boundary, including positive slopes at zero. -/
theorem ray_adjusted (z g x : ℝ) : adjusted z g x = raySlope z g * x := by
  simp only [adjusted, ray_project, rayNormal, raySlope]
  by_cases hz : z < 0
  · have hn := neg_pos.mpr hz
    rw [if_pos hz, if_pos hz, max_eq_right hz.le, zero_sub]
    rcases le_or_gt g 0 with hg|hg
    · rw [if_pos (mul_nonpos_of_nonpos_of_nonneg hg hn.le), min_eq_left hg, add_zero]
    · rw [if_neg (not_le.mpr (mul_pos hg hn)), abs_of_pos hn, div_self hn.ne', min_eq_right hg.le]
      ring
  · rw [if_neg hz, if_neg hz, max_eq_left (not_lt.mp hz), sub_self, mul_zero, if_pos le_rfl, add_zero]

theorem ray_bound (z g : ℝ) : |raySlope z g| ≤ |g| ∧ (raySlope z g ≠ 0 → g ≠ 0) := by
  unfold raySlope
  split
  · rcases le_total g 0 with hg|hg
    · simp [min_eq_left hg]
    · simp [min_eq_right hg]
  · simp

theorem ray_linear (z g u : ℝ) (hu : 0 ≤ u) :
    g * (max z 0 - u) ≤ raySlope z g * (z - u) := by
  unfold raySlope
  split
  next hz =>
    rw [max_eq_right hz.le]
    rcases le_total g 0 with hg|hg
    · rw [min_eq_left hg]
      exact mul_le_mul_of_nonpos_left (by linarith) hg
    · rw [min_eq_right hg, zero_mul, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos hg (neg_nonpos.mpr hu)
  next hz => rw [max_eq_left (not_lt.mp hz)]
end

section
/-- Only a supporting inequality at each played point against feasible comparators is used. -/
theorem ray_regret (T : ℕ) (z g : ℕ → ℝ) (f : ℕ → ℝ → ℝ)
    (h : ∀ t < T, ∀ v : ℝ, 0 ≤ v → f t (max (z t) 0) + g t * (v - max (z t) 0) ≤ f t v)
    (u : ℝ) (hu : 0 ≤ u) : comparatorRegret f (fun t => max (z t) 0) u T ≤
      comparatorRegret (fun t x => raySlope (z t) (g t) * x) z u T := by
  simp only [comparatorRegret, ← sum_sub_distrib]
  apply sum_le_sum
  intro t ht
  rw [← mul_sub]
  exact le_trans (by linarith [h t (mem_range.mp ht) u hu]) (ray_linear (z t) (g t) u hu)
end

section
def rawSquare : Prop :=
  ∀ z g : ℝ, z ≠ project rayDomain z →
    let δ := project rayDomain z - z
    (raySlope z g)^2 = g^2 - (g * (δ / |δ|))^2
end

section
/-- The unqualified squared identity in Remark 12.6 fails even at a nonzero displacement. -/
theorem raw_refuted :
  let z : ℝ := -1
  let g : ℝ := -1
  let δ := project rayDomain z - z
  δ = 1 ∧ raySlope z g = g ∧ (raySlope z g)^2 = 1 ∧
    g^2 - (g * (δ / |δ|))^2 = 0 ∧ ¬ rawSquare := by
  simp only [rawSquare, ray_project, raySlope]
  norm_num
  refine ⟨-1, by norm_num, -1, ?_⟩
  norm_num
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def forwardUnit (δ : E) := ‖δ‖⁻¹ • δ

def branchVector (g δ : E) :=
  if inner ℝ g δ ≤ 0 then g
  else g - inner ℝ g (forwardUnit δ) • forwardUnit δ
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem forward_norm (δ : E) (hd : δ ≠ 0) : ‖forwardUnit δ‖ = 1 := by
  rw [forwardUnit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)

/-- For the fourth surrogate the squared component disappears only on the correction branch. -/
theorem branch_square (g δ : E) :
    ‖branchVector g δ‖ ^ 2 =
      ‖g‖ ^ 2 - (if inner ℝ g δ ≤ 0 then 0 else (inner ℝ g (forwardUnit δ)) ^ 2) := by
  unfold branchVector
  split
  · simp
  next h =>
    have hd : δ ≠ 0 := by
      intro he
      apply h
      simp [he]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, forward_norm δ hd,
      mul_one, sq_abs]
    ring

/-- The branch-dependent repair includes the linear form and the norm inequality. -/
theorem branch_result :
  ∀ g δ : E,
    (∀ w : E, inner ℝ (branchVector g δ) w =
      inner ℝ g w + if inner ℝ g δ ≤ 0 then 0
        else inner ℝ g (forwardUnit δ) * inner ℝ (-forwardUnit δ) w) ∧
    ‖branchVector g δ‖ ^ 2 =
      ‖g‖ ^ 2 - (if inner ℝ g δ ≤ 0 then 0 else (inner ℝ g (forwardUnit δ)) ^ 2) ∧
    ‖branchVector g δ‖ ≤ ‖g‖ := by
  intro g δ
  refine ⟨?_,branch_square g δ,?_⟩
  · intro w
    unfold branchVector
    split
    · simp
    · rw [inner_sub_left, real_inner_smul_left, inner_neg_left]
      ring
  · have hsq := branch_square g δ
    split at hsq
    · nlinarith [norm_nonneg g]
    · nlinarith [norm_nonneg g, sq_nonneg (inner ℝ g (forwardUnit δ))]
end

end BanditRL.OnlineExperts
