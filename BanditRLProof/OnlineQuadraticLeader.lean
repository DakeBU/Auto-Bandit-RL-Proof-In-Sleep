import BanditRLProof.OnlineWeightedProjection

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Algorithm 7.5 and Equation (7.9), with the bound from p. 119.
Construct trajectories and bound their actual regret with the supports used to update them.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineKTRate BanditRL.OnlineGradientDescent

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem quad_generate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain E) (ℓ : ℕ → E → EReal) (μ : ℕ → ℝ) (T : ℕ)
    (hs : ∀ i < T, ∀ y ∈ V.carrier, ∃ L : E →L[ℝ] ℝ,
      ∀ z, ℓ i y + (L (z-y) : EReal) ≤ ℓ i z)
    (hp : ∀ i < T, 0 < i → 0 < ∑ j ∈ range i, μ j) {p : E} (hx : p ∈ V.carrier) :
    ∃ x g, x 0 = p ∧ quadTrace V.carrier 0 ℓ μ x g T := by
  induction T with
  | zero =>
    exact ⟨fun _ => p,0,rfl,fun _ h => by omega,fun _ h => by omega⟩
  | succ i ih =>
    obtain ⟨x,g,hx0,ht⟩ := ih (fun j hj => hs j (by omega)) (fun j hj => hp j (by omega))
    have ex : ∃ z, z ∈ choices V.carrier 0 (quadLoss μ x g) i ∧ (i=0 → z=p) := by
      by_cases hi : i=0
      · rw [hi,empty_choices]
        exact ⟨p,hx,fun _ => rfl⟩
      · rw [equation_7_9 V μ x g i (hp i (by omega) (by omega))]
        exact ⟨_,Set.mem_singleton _,fun e => (hi e).elim⟩
    obtain ⟨z,hz,ha⟩ := ex
    obtain ⟨L,hL⟩ := hs i (by omega) z hz.1
    refine ⟨_,_,?_,quad_append ht hz L hL⟩
    by_cases hi : i=0
    · rw [hi,Function.update_self]
      exact ha hi
    · rw [Function.update_of_ne (Ne.symm hi),hx0]

theorem quad_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hv : Convex ℝ V) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ)
    (hm : ∀ i < T, 0 ≤ μ i) : curvedLosses V (quadLoss μ x g) μ T := by
  intro i hi
  refine ⟨quad_chord hv μ x g i (hm i hi),?_,?_⟩
  · intro r
    simp only [quadLoss,EReal.coe_le_coe_iff]
    apply isClosed_le _ continuous_const
    exact (g i).continuous.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  · intro z _
    refine ⟨g i + μ i • InnerProductSpace.toDual ℝ E (z-x i),fun u => ?_⟩
    have he := quad_tangent μ x g i z u
    simp only [quadLoss,EReal.toReal_coe] at he
    unfold quadLoss
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,he]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hm i hi) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))

theorem quad_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {x : ℕ → E}
    {g : ℕ → E →L[ℝ] ℝ} {T : ℕ} (hv : Convex ℝ V) (ht : quadTrace V 0 ℓ μ x g T)
    (hc : ∀ i < T, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i))
    (hp : ∀ i < T, 0 < ∑ j ∈ range (i+1), μ j) {u : E} (hu : u ∈ V) :
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      1/2 * ∑ i ∈ range T, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) := by
  have hm (i) (hi : i < T) := (hc i hi).2.2.1
  have hq := quad_family hv μ x g T hm
  refine (quad_transfer ht hc hu).trans (exact_regret hv hq ((positive_totals hq).mp hp)
    ht.1 hu g ?_)
  intro i hi z
  unfold quadLoss
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,map_sub,sub_self,norm_zero]
  linarith [mul_nonneg (div_nonneg (hm i hi) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖z-x i‖)]

theorem quad_empty_penalty (μ : ℕ → ℝ) (x : ℕ → ℝ) (g : ℕ → ℝ →L[ℝ] ℝ) :
    choices Set.univ (fun _ z => z) (quadLoss μ x g) 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := hz.2 (z-1) (Set.mem_univ _)
  simp only [obj,range_zero,sum_empty,add_zero,EReal.coe_le_coe_iff] at h
  linarith

end BanditRL.OnlineLearning.Leader
