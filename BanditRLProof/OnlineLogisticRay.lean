import BanditRLProof.OnlineMarginSublevel

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 3.5 and Problem 3.1, pp. 26 and 33.
For arbitrary nonempty finite training data, construct a fixed ray along which the empirical logistic risk approaches its infimum with an exponential error bound. Residual attainment suffices.
-/

open Finset
open scoped Classical

noncomputable section
namespace BanditRL.OnlineTraining

def signedMargins {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (z : Fin N → E) (y : Fin N → ℝ) : E →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun i => y i • innerₗ E (z i)

theorem ray_comparison {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) (u v x : E)
    (hv : ∀ i, 0 ≤ A v i ∧ (movable A i → 1 ≤ A v i))
    (t : ℝ) (ht : 0 ≤ t) :
    marginLoss (A (u + t • v)) + marginLoss (fixedMargins A x) ≤
      marginLoss (A x) + marginLoss (fixedMargins A u) +
        (∑ i, Real.exp (-A u i)) * Real.exp (-t) := by
  unfold marginLoss
  rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn : 0 ≤ Real.log (1 + Real.exp (-A x i)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : movable A i
  · have hu : Real.log (1 + Real.exp (-(A u i + t * A v i))) ≤
        Real.exp (-A u i) * Real.exp (-t) := by
      rw [← Real.exp_add]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left]
      apply Real.exp_le_exp.mpr
      linarith only [le_mul_of_one_le_right ht ((hv i).2 h)]
    simp only [fixedMargins, LinearMap.pi_apply, if_pos h, LinearMap.zero_apply]
    linarith only [hu, hn]
  · have hz : A v i = 0 :=
      le_antisymm (le_of_not_gt (fun hp => h ⟨v, fun j => (hv j).1, hp⟩)) (hv i).1
    simp only [fixedMargins, LinearMap.pi_apply, if_neg h, LinearMap.comp_apply,
      LinearMap.proj_apply, hz, mul_zero, add_zero]
    rw [add_comm (Real.log (1 + Real.exp (-A x i)))]
    exact le_add_of_nonneg_right (by positivity)

theorem logistic_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) :
    ∃ (u v : E) (C : ℝ), 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      empirical (logisticLoss z y) (u + t • v) ≤
        sInf (Set.range (empirical (logisticLoss z y))) + C * Real.exp (-t) := by
  let A := signedMargins z y
  let B := fixedMargins A
  have e (x : E) : empirical (logisticLoss z y) x = marginLoss (A x) / (N : ℝ) := by
    rfl
  obtain ⟨q, ⟨u,rfl⟩, hu⟩ := attain_margin (LinearMap.range B) (fixed_nonnegative A)
  obtain ⟨v,hv⟩ := common_escape A
  let D := ∑ i, Real.exp (-A u i)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd : 0 < D := sum_pos (s := univ) (fun i _ => Real.exp_pos _) univ_nonempty
  refine ⟨u,v,D / N, div_pos hd hn, fun t ht => ?_⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have h := ray_comparison A u v x hv t ht
  have hmin : marginLoss (fixedMargins A u) ≤ marginLoss (fixedMargins A x) :=
    hu _ ⟨x,rfl⟩
  rw [e,e,div_mul_eq_mul_div,← sub_div]
  apply div_le_div_of_nonneg_right _ hn.le
  unfold D
  linarith only [h,hmin]

end BanditRL.OnlineTraining
