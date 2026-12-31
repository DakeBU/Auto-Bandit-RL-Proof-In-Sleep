import BanditRLProof.OnlineQuadraticTrace

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Algorithm 7.5 and Equation (7.9), with the bound from p. 119.
Transfer actual regret to the centered models and compute their Euclidean geometry.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineKTRate BanditRL.OnlineGradientDescent

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem quad_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → EReal} {m : ℝ} (hc : normCurvature (fun z => ‖z‖) f V m)
    {p u : E} (hp : p ∈ V) (hu : u ∈ V) (L : E →L[ℝ] ℝ)
    (hs : ∀ z, f p + (L (z-p) : EReal) ≤ f z) :
    (f p).toReal - (f u).toReal ≤ L (p-u) - m / 2 * ‖p-u‖^2 := by
  have h := stronglyConvex_support_growth f V m hc.2.1 hc.2.2.2.2.1 hc.2.2.2.1
    hc.2.2.1 hc.2.2.2.2.2 p hp L (fun z _ => hs z) u hu
  rw [norm_sub_rev u p,map_sub] at h
  rw [map_sub]
  linarith

theorem quad_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {T : ℕ} (ht : quadTrace V ψ ℓ μ x g T)
    (hc : ∀ i < T, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    {u : E} (hu : u ∈ V) :
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      comparatorRegret (fun i z => (quadLoss μ x g i z).toReal) x u T := by
  unfold comparatorRegret
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have ht' := mem_range.mp hi
  have h := quad_gap (hc i ht') (ht.1 i ht').1 hu (g i) (ht.2 i ht')
  refine h.trans_eq ?_
  simp only [quadLoss,EReal.toReal_coe,sub_self,norm_zero,map_sub]
  rw [norm_sub_rev u (x i)]
  ring

theorem quad_chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (hm : 0 ≤ μ i) :
    normCurvature (fun z => ‖z‖) (quadLoss μ x g i) V (μ i) := by
  have hp : GroupNorm.normLaw (fun z : E => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  have hf : SourceProper (quadLoss μ x g i) :=
    ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : V ⊆ effectiveDomain (quadLoss μ x g i) := fun _ _ => EReal.coe_lt_top _
  apply (curvature_real_iff hp hf hm hd hv).mpr
  intro u hu v hv' a ha hb
  have h := (distance_curvature hv (x i)).2 hu hv' ha.le (sub_nonneg.mpr hb.le)
    (show a+(1-a)=1 by ring)
  simp only [smul_eq_mul] at h
  simp only [quadLoss,EReal.toReal_coe,map_add,map_smul,smul_eq_mul]
  rw [norm_sub_rev _ (x i),norm_sub_rev u (x i),norm_sub_rev v (x i)]
  linarith only [mul_le_mul_of_nonneg_left h hm]

theorem quad_tangent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (z u : E) :
    (quadLoss μ x g i u).toReal =
      (quadLoss μ x g i z).toReal +
        (g i + μ i • InnerProductSpace.toDual ℝ E (z-x i)) (u-z) + μ i / 2 * ‖u-z‖^2 := by
  have he : ‖u-x i‖^2 = ‖z-x i‖^2 + 2 * inner ℝ (z-x i) (u-z) + ‖u-z‖^2 := by
    rw [show u-x i = z-x i+(u-z) by abel,norm_add_sq_real]
  simp only [quadLoss,EReal.toReal_coe,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,InnerProductSpace.toDual_apply_apply]
  rw [he,map_sub]
  ring

end BanditRL.OnlineLearning.Leader
