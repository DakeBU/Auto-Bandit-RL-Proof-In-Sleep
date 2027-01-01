import BanditRLProof.OnlineExactStability

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, with Definition 4.1 on p. 34 and the step argument from p. 101.
Separate the logarithmic specialization from the zero-curvature obstruction.
-/

open Set Finset BanditRL.OnlineConvex

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem corollary_7_25 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T)
    (hp : ∀ i < T, 0 < ∑ j ∈ range (i+1), μ j) :
    (∀ p ∈ V, ∃ x, x 0 = p ∧ play V 0 ℓ x (T+1)) ∧
    (∀ i < T, ∃! z, z ∈ choices V 0 ℓ (i+1)) ∧
    ∀ x, play V 0 ℓ x T → ∀ u ∈ V, ∀ g : ℕ → E →L[ℝ] ℝ,
      (∀ i < T, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) →
      comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
        1/2 * ∑ i ∈ range T, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) := by
  have h0 := (positive_totals h).mp hp
  obtain ⟨⟨y,hy⟩,hu⟩ := exact_decisions hn hc hv h h0
  refine ⟨?_,hu,?_⟩
  · intro p hp'
    refine ⟨Function.update y 0 p,Function.update_self _ _ _,?_⟩
    intro i hi
    cases i with
    | zero => rw [Function.update_self,empty_choices]; exact hp'
    | succ i =>
      rw [Function.update_of_ne (Nat.succ_ne_zero i)]
      exact hy _ hi
  · intro x hx u hu' g hg
    exact exact_regret hv h h0 hx hu' g hg

theorem exact_logarithm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T) {m : ℝ} (hm : 0 < m) (hl : ∀ i < T, m ≤ μ i)
    {x : ℕ → E} (hx : play V 0 ℓ x T) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < T, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z)
    (G : ℝ) (hb : ∀ i < T, ‖g i‖ ≤ G) :
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      G^2 / (2*m) * (1 + Real.log T) := by
  apply (exact_regret hv h (fun hT => lt_of_lt_of_le hm (hl 0 hT)) hx hu g hg).trans
  have hc := BanditRL.OnlineSubgradientPolicy.harmonic_cost m G hm T (fun i => ‖g i‖)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2)
  rw [div_eq_inv_mul] at hc
  rw [one_div]
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_
  · exact sum_pos (fun _ _ => hm) nonempty_range_add_one
  · exact sum_le_sum fun j hj => hl j
      (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))

theorem affine_zero_curvature (T : ℕ) :
    curvedLosses univ (fun _ (z : ℝ) => (z : EReal)) (fun _ => 0) T := by
  intro i hi
  refine ⟨(curvature_ambient_iff _ _ _).mpr ?_,?_,?_⟩
  · refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,0,rfl⟩,le_rfl,
      fun _ _ => EReal.coe_lt_top _,convex_univ,?_⟩
    intro x hx y hy a ha hb
    simp only [smul_eq_mul,zero_div,zero_mul,EReal.coe_zero,sub_zero,
      ← EReal.coe_mul,← EReal.coe_add,le_refl]
  · intro r
    simpa only [EReal.coe_le_coe_iff] using (isClosed_Iic (a := r))
  · intro x hx
    refine ⟨ContinuousLinearMap.id ℝ ℝ,?_⟩
    intro z
    simp only [ContinuousLinearMap.id_apply,← EReal.coe_add,add_sub_cancel,le_refl]

theorem zero_start_failure (a b : ℝ) (hab : b < a) :
    let ℓ : ℕ → ℝ → EReal := fun _ z => (z : EReal)
    let g := ContinuousLinearMap.id ℝ ℝ
    play univ 0 ℓ (fun _ => a) 1 ∧
    (∀ z, ℓ 0 a + (g (z-a) : EReal) ≤ ℓ 0 z) ∧
    (‖g‖^2 / (2 * (0:ℝ))) <
      comparatorRegret (fun i z => (ℓ i z).toReal) (fun _ => a) b 1 ∧
    choices univ 0 ℓ 1 = ∅ := by
  intro ℓ g
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [show i = 0 by omega,empty_choices]
    exact mem_univ _
  · intro z
    simp only [ℓ,g,ContinuousLinearMap.id_apply,← EReal.coe_add,add_sub_cancel,le_refl]
  · simpa [comparatorRegret,ℓ] using sub_pos.mpr hab
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hl := hx.2 (x-1) (mem_univ _)
    have hle : x ≤ x-1 := by
      simpa only [obj,ℓ,Pi.zero_apply,EReal.coe_zero,zero_add,sum_range_one,
        EReal.coe_le_coe_iff] using hl
    linarith

end BanditRL.OnlineLearning.Leader
