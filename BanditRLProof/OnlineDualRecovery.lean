import BanditRLProof.OnlineDualRegularity

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.26, pp. 73–74. Evaluate the smooth upper bound at one displacement
attaining the double dual norm to recover a global quadratic support.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem recover_quadratic :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (f : E → EReal) (μ : ℝ),
    SourceProper f → SourceClosed f → IsConvexExtended f → 0 < μ →
    (∃ x, (SourceSubdifferential f x).Nonempty) →
    smoothConjugate p f μ → quadraticSupports p f μ := by
  intro E inst ip fd p hp f μ hf hcl hv hm _ hs x u hx y
  obtain ⟨finite,hs⟩ := hs
  let h := fun w => (fenchelConjugate f w).toReal
  have hval (v : E) : fenchelConjugate f v = (h v : EReal) := by
    obtain ⟨r,hr⟩ := finite v
    simp [h,hr]
  have hdom : effectiveDomain (fenchelConjugate f) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    change fenchelConjugate f v < ⊤
    rw [hval]
    exact EReal.coe_lt_top _
  have hd : DifferentiableAt ℝ h u := by
    obtain ⟨W,hW,hsub,hw⟩ := hs.2.1
    exact hw.differentiableAt (hW.mem_nhds (hsub (Set.mem_univ u)))
  have grad : x = gradient h u := by
    apply subgradient_eq_gradient_at_interior _ (fenchel_ne_bot f hf) u _ hd
    · exact (fenchel_exchange f hf hcl hv x u).mp hx
    · simp [hdom]
  have der : HasGradientAt h x u := by rw [grad]; exact hd.hasGradientAt
  have fx := EReal.coe_toReal (show f x < ⊤ from subgradient_point_finite f hf x u hx).ne (hf.1 x)
  by_cases hy : f y = ⊤
  · rw [hy]
    exact le_top
  have fy := EReal.coe_toReal hy (hf.1 y)
  have dp := dual_norm_law hp
  obtain ⟨v,hv₁,he⟩ := (dual_bounds dp (y-x)).1
  rw [dual_involution hp] at he
  let t := μ * p (y-x)
  have ht : 0 ≤ t := mul_nonneg hm.le (hp.1 _)
  have hub : 1/μ/2 * dualSize p (t • v)^2 ≤ μ/2 * p (y-x)^2 := by
    have hl : dualSize p (t • v) ≤ t := by
      rw [dp.2.2.1,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht hv₁
    calc
      _ ≤ 1/μ/2 * t^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (dp.1 _) hl 2) (by positivity)
      _ = _ := by unfold t; field_simp
  have hr := (le_abs_self _).trans (smooth_remainder dp hs u (u+t • v) (fun _ _ => Set.mem_univ _))
  change h (u+t • v) - h u - fderiv ℝ h u _ ≤ _ at hr
  rw [add_sub_cancel_left,der.hasFDerivAt.fderiv] at hr
  have hxv : (InnerProductSpace.toDual ℝ E x) (t • v) = t * inner ℝ x v :=
    real_inner_smul_right _ _ _
  rw [hxv] at hr
  have hcx := (fenchel_contact f hf x u).2
  have eq := hcx.2.mp (hcx.1.mp hx)
  rw [← fx,hval,← EReal.coe_add,EReal.coe_eq_coe_iff] at eq
  have lower := (fenchel_contact f hf y (u+t • v)).1
  rw [← fy,hval,← EReal.coe_add,EReal.coe_le_coe_iff,inner_add_left,real_inner_smul_left,
    real_inner_comm y v] at lower
  have he' := congrArg (fun r => t*r) he
  rw [inner_sub_left] at he'
  change t * (inner ℝ y v - inner ℝ x v) = t * p (y-x) at he'
  rw [← fx,← fy,← EReal.coe_add,EReal.coe_le_coe_iff,inner_sub_right]
  unfold t at *
  linarith only [eq,lower,he',hr,hub]

end BanditRL.OnlineConvex
