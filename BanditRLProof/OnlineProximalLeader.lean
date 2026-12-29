import BanditRLProof.OnlineVariableLeader
import BanditRLProof.OnlineKTRateRules
/-!
Orabona v10, Remark 7.8 and Example 7.9 (printed p. 103).
A fixed penalty gives identical correction terms. Centered squared distances
give one unit of curvature per past decision. The finite trajectory and
linear regret theorems are derived consequences of this construction.
-/

open Set Finset BanditRL.OnlineKTRate
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- Half the sum of squared distances to the decisions strictly before this round. -/
def centers {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (i : ℕ) (z : E) : ℝ :=
  (∑ j ∈ range i, ‖x j - z‖^2) / 2

section
/-- With a fixed penalty the two correction points give the same bounds. -/
theorem fixed_bounds :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (f : E → ℝ) (ℓ : ℕ → E → EReal) (i : ℕ)
    (x y : E) (μ : ℝ) (g : E →L[ℝ] ℝ),
    let ψ := fun _ : ℕ => f
    IsMinOn (fun z => ψ (i+1) z - ψ i z) V x ∧
    (∀ z, obj ψ ℓ (i+1) z = obj ψ ℓ i z + ℓ i z) ∧
    (stepBounds ψ ℓ i x y y μ g ↔ stepBounds ψ ℓ i x y x μ g) := by
  intro E _ _ V f ℓ i x y μ g ψ
  refine ⟨fun _ _ => by simp [ψ],?_,by simp [stepBounds,ψ]⟩
  intro z
  rw [obj_update]
  simp [ψ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E}

omit [InnerProductSpace ℝ E] in
/-- The next regularizer adds one half squared distance to the latest decision. -/
theorem centers_succ (x : ℕ → E) (i : ℕ) (z : E) :
    centers x (i+1) z = centers x i z + ‖x i-z‖^2 / 2 := by
  rw [centers,centers,sum_range_succ,add_div]

/-- A translated half squared norm contributes one unit of curvature. -/
theorem distance_curvature (hv : Convex ℝ V) (p : E) :
    StrongConvexOn V 1 (fun z => ‖p-z‖^2 / 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨hv,?_⟩
  intro x _ y _ a b _ _ hab
  have hb : b = 1-a := by linarith
  simp only [norm_sub_sq_real,inner_add_right,real_inner_smul_right,smul_eq_mul,hb]
  exact le_of_eq (by ring)

/-- Curvature equals the number of earlier centers and the increment is minimized at the play. -/
theorem centers_geometry :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (x : ℕ → E) (i : ℕ), Convex ℝ V →
    StrongConvexOn V (i:ℝ) (centers x i) ∧
    IsMinOn (fun z => centers x (i+1) z - centers x i z) V (x i) := by
  intro E _ _ V x i hv
  constructor
  · induction i with
    | zero =>
      have he : centers x 0 = fun _ => 0 := by funext z; simp [centers]
      rw [he,Nat.cast_zero,strongConvexOn_zero]
      exact convexOn_const 0 hv
    | succ i ih =>
      refine ⟨hv,?_⟩
      intro u hu v hv' a b ha hb hab
      have h1 := ih.2 hu hv' ha hb hab
      have h2 := (distance_curvature hv (x i)).2 hu hv' ha hb hab
      simp only [centers_succ,Nat.cast_succ,smul_eq_mul] at h1 h2 ⊢
      linarith
  · intro z _
    change centers x (i+1) (x i) - centers x i (x i) ≤ centers x (i+1) z - centers x i z
    rw [centers_succ,centers_succ,sub_self,norm_zero]
    nlinarith [sq_nonneg ‖x i-z‖]
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} {x y : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {i T : ℕ} {p : E}

/-- Linear losses supply their own relative supports on every feasible set. -/
theorem linear_supported {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : ℕ → X →L[ℝ] ℝ) (V : Set X) (T : ℕ) : supportedLosses V (linear g) T := by
  intro i _ x _
  refine ⟨by simp only [linear,EReal.toReal_coe],g i,?_⟩
  intro z _
  simp only [linear,EReal.toReal_coe,map_sub]
  linarith

/-- Each noninitial prefix has closed sublevels and a support at its attained minimum. -/
theorem centers_regular [FiniteDimensional ℝ E] (hv : IsClosed V) (hc : Convex ℝ V)
    (hn : V.Nonempty) (g : ℕ → E →L[ℝ] ℝ) (x : ℕ → E) (i : ℕ) :
    regularOn V (obj (centers x) (linear g) (i+1)) ((i:ℝ)+1) := by
  have hm : 0 < (i:ℝ)+1 := by positivity
  have h : penaltyLaw V (centers x (i+1)) ((i:ℝ)+1) := by
    refine ⟨hn,hv,hm,?_,?_⟩
    · simpa only [Nat.cast_succ] using (centers_geometry V x (i+1) hc).1
    · intro r
      have hcont : Continuous (centers x (i+1)) := by unfold centers; fun_prop
      exact hv.inter (isClosed_le hcont continuous_const)
  let F := fun z => centers x (i+1) z + ∑ j ∈ range (i+1), ((linear g) j z).toReal
  have hf : penaltyLaw V F ((i:ℝ)+1) :=
    prefix_law h (linear_supported g V (i+1)) le_rfl
  have he : obj (centers x) (linear g) (i+1) = fun z => (F z : EReal) := by
    funext z
    exact obj_on_set _ (linear_supported g univ (i+1)) le_rfl (mem_univ z)
  obtain ⟨p,hp,_⟩ := closed_minimum V F _ hf
  rw [he]
  simp only [regularOn,EReal.toReal_coe,EReal.coe_le_coe_iff]
  exact ⟨hm,fun _ _ => trivial,hf.2.2.2.1,hf.2.2.2.2,p,hp.1,0,
    fun z hz => by simpa using (show F p ≤ F z from hp.2 hz)⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E} {V : Set E} {i : ℕ}

/-- With no history every feasible initialization is legal. -/
theorem centers_initial (x : ℕ → E) (V : Set E) (ℓ : ℕ → E → EReal) :
    choices V (centers x) ℓ 0 = V := by
  ext p
  simp [choices,obj,centers]

/-- Choices depend on strict prefixes of both the centers and the observed losses. -/
theorem centers_history {ℓ k : ℕ → E → EReal}
    (hx : ∀ j < i, x j = y j) (hl : ∀ j < i, ℓ j = k j) :
    choices V (centers x) ℓ i = choices V (centers y) k i := by
  have he (z) : obj (centers x) ℓ i z = obj (centers y) k i z := by
    have hc : centers x i z = centers y i z := by
      unfold centers
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [hx j (mem_range.mp hj)]
    rw [obj,obj,hc]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hl j (mem_range.mp hj)]
  ext p
  simp only [choices,mem_setOf_eq,he]
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} {x y : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {i T : ℕ} {p : E}

/-- Append the next decision without revising any earlier center. -/
theorem centers_extend [FiniteDimensional ℝ E] (hv : IsClosed V) (hc : Convex ℝ V)
    (hn : V.Nonempty) (hx : play V (centers x) (linear g) x T) :
    ∃ y, play V (centers y) (linear g) y (T+1) ∧ ∀ j < T, y j = x j := by
  have hn' : (choices V (centers x) (linear g) T).Nonempty := by
    cases T with
    | zero => rwa [centers_initial]
    | succ i =>
      exact (unique_choice V (centers x) (linear g) (i+1) _ (centers_regular hv hc hn g x i)).exists
  obtain ⟨z,hz⟩ := hn'
  let y := fun j => if j < T then x j else z
  have he (j) (hj : j < T) : y j = x j := if_pos hj
  refine ⟨y,?_,he⟩
  intro i hi
  rw [centers_history (y := x) (k := linear g) (fun j hj => he j (by omega)) (fun _ _ => rfl)]
  by_cases ht : i < T
  · rw [he i ht]
    exact hx i ht
  · have h : y i = z := if_neg ht
    rw [h,show i = T by omega]
    exact hz

/-- Matching initialization and identical past feedback force the same current decision. -/
theorem centers_past [FiniteDimensional ℝ E] {k : ℕ → E →L[ℝ] ℝ}
    (hv : IsClosed V) (hc : Convex ℝ V) (hx : play V (centers x) (linear g) x T)
    (hy : play V (centers y) (linear k) y T) (h0 : x 0 = y 0)
    (hi : i < T) (hg : ∀ j < i, g j = k j) : x i = y i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h0
    | succ i =>
      have he : ∀ j < i+1, x j = y j := fun j hj =>
        ih j hj (by omega) (fun l hl => hg l (by omega))
      have hl : ∀ j < i+1, linear g j = linear k j := by
        intro j hj
        funext z
        simp only [linear,hg j hj]
      have hxy := hx (i+1) hi
      rw [centers_history he hl] at hxy
      exact (unique_choice V (centers y) (linear k) (i+1) _
        (centers_regular hv hc ⟨_,hxy.1⟩ k y i)).unique hxy (hy _ hi)

/-- A supplied first point determines a unique finite prefix including the auxiliary play. -/
theorem centers_path :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (g : ℕ → E →L[ℝ] ℝ) (p : E) (T : ℕ),
    IsClosed V → Convex ℝ V → p ∈ V →
    ∃ x : ℕ → E, x 0 = p ∧ play V (centers x) (linear g) x (T+1) ∧
      ∀ y : ℕ → E, y 0 = p → play V (centers y) (linear g) y (T+1) →
        ∀ i ≤ T, x i = y i := by
  intro E _ _ _ V g p T hv hc hp
  have he (n : ℕ) : ∃ x : ℕ → E, x 0 = p ∧ play V (centers x) (linear g) x (n+1) := by
    induction n with
    | zero =>
      refine ⟨fun _ => p,rfl,?_⟩
      intro i hi
      rw [show i = 0 by omega,centers_initial]
      exact hp
    | succ n ih =>
      obtain ⟨x,h0,hx⟩ := ih
      obtain ⟨y,hy,he⟩ := centers_extend hv hc ⟨p,hp⟩ hx
      exact ⟨y,(he 0 (by omega)).trans h0,hy⟩
  obtain ⟨x,h0,hx⟩ := he T
  refine ⟨x,h0,hx,?_⟩
  intro y hy0 hy i hi
  exact centers_past hv hc hx hy (h0.trans hy0.symm) (by omega) (fun _ _ => rfl)
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} {x y : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {i T : ℕ} {p : E}

/-- The current center pays no penalty increment, leaving only the squared dual cost. -/
theorem centers_cost [FiniteDimensional ℝ E] (hv : IsClosed V) (hc : Convex ℝ V)
    (hx : x i ∈ choices V (centers x) (linear g) i) {z : E} (hz : z ∈ V) :
    let F := fun t u => centers x t u + ∑ j ∈ range t, g j u
    F i (x i) - F (i+1) z + g i (x i) ≤ ‖g i‖^2/(2*((i:ℝ)+1)) := by
  intro F
  have hs (u) (_ : u ∈ V) : linear g i (x i) + (g i (u-x i) : EReal) ≤ linear g i u := by
    simp only [linear,← EReal.coe_add,EReal.coe_le_coe_iff,map_sub]
    linarith
  have hb := (proximal_step V (centers x) (linear g) i _ (x i) hx
    (centers_geometry V x i hc).2 (centers_regular hv hc ⟨_,hx.1⟩ g x i)).2 z hz (g i) hs
  have h := hb.1.trans hb.2
  have he (t : ℕ) (w : E) : (obj (centers x) (linear g) t w).toReal = F t w := by
    simp only [obj,linear,← sum_cast,← EReal.coe_add,EReal.toReal_coe,F]
  have h0 : centers x (i+1) (x i) = centers x i (x i) := by simp [centers_succ]
  rw [he,he,h0,sub_self,add_zero] at h
  simpa only [linear,EReal.toReal_coe] using h
end

section
/-- Linear FTRL-Proximal pays the comparator-distance sum and a harmonic sequence of dual costs. -/
theorem centers_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (g : ℕ → E →L[ℝ] ℝ) (x : ℕ → E) (T : ℕ) (u : E),
    IsClosed V → Convex ℝ V → play V (centers x) (linear g) x T → u ∈ V →
    comparatorRegret (fun i z => g i z) x u T ≤
      (∑ i ∈ range T, ‖x i - u‖^2) / 2 + ∑ i ∈ range T, ‖g i‖^2/(2*((i:ℝ)+1)) := by
  intro E _ _ _ V g x T u hv hc hx hu
  obtain ⟨y,hy,he⟩ := centers_extend hv hc ⟨u,hu⟩ hx
  let F := fun t z => centers y t z + ∑ j ∈ range t, g j z
  have hlast : F T (y T) ≤ F T u := by
    have h := (hy T (by omega)).2 u hu
    simpa only [obj,linear,← sum_cast,← EReal.coe_add,EReal.coe_le_coe_iff] using h
  have hs : (∑ i ∈ range T, (F i (y i) - F (i+1) (y (i+1)) + g i (x i))) ≤
      ∑ i ∈ range T, ‖g i‖^2/(2*((i:ℝ)+1)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [← he i hi']
    exact centers_cost hv hc (hy i (by omega)) (hy (i+1) (by omega)).1
  have ht : centers y T u = (∑ i ∈ range T, ‖x i - u‖^2) / 2 := by
    unfold centers
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [he i (mem_range.mp hi)]
  have h0 : centers y 0 (y 0) = 0 := by simp [centers]
  rw [real_balance (fun i z => g i z) hy x u]
  change centers y T u - centers y 0 (y 0) +
    (∑ i ∈ range T, (F i (y i) - F (i+1) (y (i+1)) + g i (x i))) + F T (y T) - F T u ≤ _
  rw [ht,h0,sub_zero]
  linarith
end

end BanditRL.OnlineLearning.Leader
