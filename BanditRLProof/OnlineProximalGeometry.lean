import BanditRLProof.OnlineProximalOperator

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, Equation (7.8) and its immediate consequences.
Recover Euclidean projection from the indicator, compare two centers and characterize all fixed points.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineLearning.Leader (distance_curvature)

noncomputable section

namespace BanditRL.OnlineConvex

theorem prox_indicator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Domain E) {η : ℝ} (hη : 0 < η) (v : E) :
    prox (extendedIndicator V.carrier) η v = project V v := by
  have hf := (sourceProper_indicator_iff V.carrier).mpr V.nonempty
  have hc := (sourceClosed_indicator_iff V.carrier).mpr V.closed
  have hv := (convex_indicator_iff V.carrier).mpr V.convex
  let p := prox (extendedIndicator V.carrier) η v
  have hm := (prox_spec _ hf hc hv hη v p).mp rfl
  have hs := (prox_optimality _ hf hv hη v p).mp hm
  rw [indicator_subdifferential_eq_normalCone _ V.nonempty V.convex] at hs
  refine (project_eq_of_variational V v p hs.1 ?_).symm
  intro y hy
  have h := hs.2 y hy
  rw [real_inner_smul_left] at h
  exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hη)

theorem prox_firm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) (w : E) :
    ‖prox f η v - prox f η w‖^2 ≤ inner ℝ (prox f η v - prox f η w) (v-w) := by
  let p := prox f η v
  let q := prox f η w
  obtain ⟨hp,hpv⟩ := prox_growth f hf hv hη v p ((prox_spec f hf hc hv hη v p).mp rfl)
  obtain ⟨hq,hqw⟩ := prox_growth f hf hv hη w q ((prox_spec f hf hc hv hη w q).mp rfl)
  have h₁ := hpv q hq
  have h₂ := hqw p hp
  change ‖p-q‖^2 ≤ inner ℝ (p-q) (v-w)
  rw [norm_sub_rev q p] at h₁
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem prox_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) (w : E) :
    ‖prox f η v - prox f η w‖ ≤ ‖v-w‖ := by
  have h := (prox_firm f hf hc hv hη v w).trans (real_inner_le_norm _ _)
  rw [sq] at h
  by_contra! hlt
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hlt ((norm_nonneg _).trans_lt hlt))) h

theorem prox_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) :
    prox f η v = v ↔ ∀ z, f v ≤ f z := by
  rw [eq_comm,prox_spec f hf hc hv hη,prox_optimality f hf hv hη,sub_self,smul_zero,
    ← minimum_support f hf v]
  exact ⟨fun h z => h (mem_univ z),fun h z _ => h z⟩

end BanditRL.OnlineConvex
