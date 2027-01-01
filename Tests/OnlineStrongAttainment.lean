import BanditRLProof.OnlineStrongAttainment
open Set
open BanditRL.OnlineConvex
namespace Tests.AttainCanary

/-- A compact domain alone cannot rule out a value of negative infinity. -/
theorem bottom_allowed :
    ∃ x ∈ ({0} : Set ℝ), IsMinOn (fun _ => (⊥ : EReal)) {0} x ∧
      (fun _ : ℝ => (⊥ : EReal)) x = ⊥ := by
  obtain ⟨x,hx,hm,_⟩ := compact_minimum (fun _ : ℝ => (⊥ : EReal)) {0}
    continuous_const.lowerSemicontinuous isCompact_singleton
    ⟨0,rfl,show (⊥ : EReal) < ⊤ from bot_lt_top⟩
  exact ⟨x,hx,hm,rfl⟩

theorem square_strong {V : Set ℝ} (hV : Convex ℝ V) :
    StrongConvexOn V 2 (fun x => x^2) := by
  refine ⟨hV,?_⟩
  intro x _ y _ a b _ _ hab
  have hb : b = 1-a := by linarith
  simp only [hb,Real.norm_eq_abs,sq_abs,smul_eq_mul]
  exact le_of_eq (by ring)

/-- On the closed ray the quadratic has a unique minimizer, including the endpoint. -/
theorem closed_ray : ∃! x : ℝ, x ∈ Ici 0 ∧ IsMinOn (fun t => t^2) (Ici 0) x := by
  apply real_minimum _ _ 2 (by norm_num) (square_strong (convex_Ici _))
  · intro r
    exact isClosed_Ici.inter (isClosed_le (continuous_id.pow 2) continuous_const)
  · refine ⟨0,by simp,0,?_⟩
    intro z _
    simpa using sq_nonneg z

/-- Removing the endpoint preserves curvature and a support, but destroys attainment. -/
theorem open_ray : StrongConvexOn (Ioi (0:ℝ)) 2 (fun x => x^2) ∧
    (∃ p ∈ Ioi (0:ℝ), ∃ g : ℝ →L[ℝ] ℝ, ∀ z ∈ Ioi (0:ℝ), p^2 + g (z-p) ≤ z^2) ∧
    ¬ ∃ x ∈ Ioi (0:ℝ), IsMinOn (fun t => t^2) (Ioi 0) x := by
  refine ⟨square_strong (convex_Ioi _),⟨1,by simp,(2 : ℕ) • ContinuousLinearMap.id ℝ ℝ,?_⟩,?_⟩
  · intro z _
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,two_smul]
    nlinarith [sq_nonneg (z-1)]
  · rintro ⟨x,hx,hmin⟩
    have hx' : 0 < x := hx
    have h : x^2 ≤ (x/2)^2 := hmin (show x/2 ∈ Ioi (0:ℝ) from half_pos hx')
    nlinarith [sq_pos_of_pos hx']

end Tests.AttainCanary
