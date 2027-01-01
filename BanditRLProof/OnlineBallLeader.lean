import BanditRLProof.OnlineLeaderPotential
/-!
Orabona v10, Example 7.12 (printed p. 106).
Project onto the unit ball. Compare the printed regularizer at the next
date with the alternative schedule that gives the printed update. A scalar
linear-loss example separates the two schedules and projected descent.
-/

open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineSubgradientDescent
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- Clip a vector radially to the closed unit ball, fixing the zero vector. -/
def radialClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) : E :=
  min 1 ‖z‖⁻¹ • z

/-- Quadratic penalty with a date-dependent real coefficient. -/
def ballPenalty {E : Type*} [NormedAddCommGroup E] (a : ℕ → ℝ) (i : ℕ) (z : E) : ℝ :=
  a i / 2 * ‖z‖^2

section
open BanditRL.OnlineGradientDescent

/-- Characterize membership in the unit ball by a norm inequality. -/
theorem ball_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) :
    z ∈ (ball E).carrier ↔ ‖z‖ ≤ 1 := by
  simp [ball]

/-- The nearest point is characterized by comparison with all feasible distances. -/
theorem nearest_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : BanditRL.OnlineGradientDescent.Domain E) (z p : E) :
    (p ∈ V.carrier ∧ ∀ w ∈ V.carrier, ‖z - p‖ ≤ ‖z - w‖) ↔ p = project V z := by
  have hl : BddBelow (Set.range (fun w : V.carrier => ‖z - w.val‖)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,rfl⟩
    exact norm_nonneg _
  constructor
  · rintro ⟨hp,h⟩
    haveI : Nonempty V.carrier := ⟨⟨p,hp⟩⟩
    apply (project_existsUnique V z).unique _ (project_spec V z)
    exact ⟨hp,le_antisymm (le_ciInf fun w => h w w.property) (ciInf_le hl ⟨p,hp⟩)⟩
  · rintro rfl
    refine ⟨(project_spec V z).1,fun w hw => ?_⟩
    rw [(project_spec V z).2]
    exact ciInf_le hl ⟨w,hw⟩

/-- Clipping inside the unit ball fixes even the zero vector. -/
theorem clip_inside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) (hz : ‖z‖ ≤ 1) : radialClip z = z := by
  by_cases h : z = 0
  · simp [radialClip,h]
  rw [radialClip,min_eq_left ((one_le_inv₀ (norm_pos_iff.mpr h)).mpr hz),one_smul]

/-- Outside the ball radial clipping attains the reverse triangle lower bound. -/
theorem clip_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) (hz : 1 < ‖z‖) : ‖radialClip z‖ = 1 ∧ ‖z - radialClip z‖ = ‖z‖ - 1 := by
  have hn : 0 < ‖z‖ := by linarith
  have hi := inv_le_one_of_one_le₀ hz.le
  rw [radialClip,min_eq_right hi]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  · rw [show z - ‖z‖⁻¹ • z = ((1:ℝ) - ‖z‖⁻¹) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi),sub_mul,one_mul,inv_mul_cancel₀ hn.ne']

/-- The existing metric projection is exactly the source radial update. -/
theorem ball_projection :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (z : E),
    BanditRL.OnlineGradientDescent.project (ball E) z = radialClip z := by
  intro E _ _ _ z
  symm
  apply (nearest_iff _ _ _).mp
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [clip_inside z h]
    exact ⟨(ball_mem _).mpr h,fun w _ => by simp⟩
  obtain ⟨hp,he⟩ := clip_outside z h
  refine ⟨(ball_mem _).mpr hp.le,fun w hw => ?_⟩
  rw [he]
  exact (sub_le_sub_left ((ball_mem _).mp hw) _).trans (norm_sub_norm_le z w)
end

section
/-- Complete the square at the scaled negative sum of past vectors. -/
theorem ball_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → ℝ) (g : ℕ → E) (i : ℕ) (ha : 0 < a i) (z : E) :
    let c := (a i)⁻¹ • dualState g i
    ballPenalty a i z + (∑ j ∈ range i, inner ℝ (g j) z) =
      a i / 2 * (‖c-z‖^2 - ‖c‖^2) := by
  intro c
  have he : a i * inner ℝ c z = -(∑ j ∈ range i, inner ℝ (g j) z) := by
    unfold c dualState
    rw [real_inner_smul_left,inner_neg_left,sum_inner,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  rw [norm_sub_sq_real,ballPenalty]
  linarith

/-- Comparing the regularized objective is equivalent to comparing distances to its center. -/
theorem ball_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → ℝ) (g : ℕ → E) (i : ℕ) (ha : 0 < a i) (z y : E) :
    let c := (a i)⁻¹ • dualState g i
    let F := obj (ballPenalty a) (fun j x => (inner ℝ (g j) x : EReal)) i
    F z ≤ F y ↔ ‖c-z‖ ≤ ‖c-y‖ := by
  intro c F
  unfold F
  rw [linear_objective,linear_objective,EReal.coe_le_coe_iff,ball_square a g i ha z,
    ball_square a g i ha y,mul_le_mul_iff_right₀ (half_pos ha),sub_le_sub_iff_right,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- The whole minimizing set is the singleton obtained by radial projection. -/
theorem ball_choices :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℕ → ℝ) (g : ℕ → E) (i : ℕ), 0 < a i →
    choices (ball E).carrier (ballPenalty a) (fun j z => (inner ℝ (g j) z : EReal)) i =
      {radialClip ((a i)⁻¹ • dualState g i)} := by
  intro E _ _ _ a g i ha
  let c := (a i)⁻¹ • dualState g i
  ext z
  rw [mem_singleton_iff,← ball_projection c,← nearest_iff]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun _ => ball_order a g i ha z y
end

section
/-- The ambient support chosen for a linear loss is its coefficient vector. -/
theorem linear_current {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g x : E) :
    currentSubgradient (fun z => (inner ℝ g z : EReal)) x = g := by
  simpa only [add_zero] using BanditRL.OnlineUnboundedOSD.currentSubgradient_affine g x 0

/-- Project the preceding iterate minus the current scaled feedback vector. -/
theorem ball_osd :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ℕ → E),
    let η := fun i : ℕ => (Real.sqrt ((i:ℝ)+1))⁻¹
    let x := iterate (ball E) η (fun i z => (inner ℝ (g i) z : EReal)) 0
    x 0 = 0 ∧ ∀ i, x (i+1) = radialClip (x i - η i • g i) := by
  intro E _ _ _ g η x
  refine ⟨rfl,?_⟩
  intro i
  unfold x
  rw [iterate,step,linear_current,ball_projection]
end

section
/-- Reading the displayed coefficient and reading the displayed update give different schedules. -/
theorem ball_calendar :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ℕ → E) (i : ℕ),
    let L := fun j z => (inner ℝ (g j) z : EReal)
    let a := fun j : ℕ => Real.sqrt ((j:ℝ)+1)
    let b := fun j : ℕ => Real.sqrt (max 1 (j:ℝ))
    choices (ball E).carrier (ballPenalty a) L (i+1) =
      {radialClip ((Real.sqrt ((i:ℝ)+2))⁻¹ • dualState g (i+1))} ∧
    choices (ball E).carrier (ballPenalty b) L (i+1) =
      {radialClip ((Real.sqrt ((i:ℝ)+1))⁻¹ • dualState g (i+1))} ∧
    choices (ball E).carrier (ballPenalty a) L 0 = {0} ∧
    choices (ball E).carrier (ballPenalty b) L 0 = {0} := by
  intro E _ _ _ g i L a b
  have ha (j) : 0 < a j := by unfold a; positivity
  have hb (j) : 0 < b j := by
    unfold b
    exact Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have h1 : a (i+1) = Real.sqrt ((i:ℝ)+2) := by
    unfold a
    rw [Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have h2 : b (i+1) = Real.sqrt ((i:ℝ)+1) := by
    unfold b
    rw [Nat.cast_add,Nat.cast_one,max_eq_right (by simp)]
  unfold L
  rw [ball_choices a g _ (ha (i+1)),ball_choices b g _ (hb (i+1)),
    ball_choices a g _ (ha 0),ball_choices b g _ (hb 0),h1,h2]
  simp [dualState,radialClip]

/-- The first nontrivial divided step stays strictly inside the interval. -/
theorem sqrt_two_clip :
    radialClip ((Real.sqrt 2)⁻¹ • (-1:ℝ)) = -(Real.sqrt 2)⁻¹ ∧ -(Real.sqrt 2)⁻¹ ≠ -1 := by
  have h : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  have hh := inv_lt_one_of_one_lt₀ h
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  constructor
  · rw [smul_eq_mul,mul_neg_one,clip_inside]
    rw [Real.norm_eq_abs,abs_neg,abs_of_pos hp]
    exact hh.le
  · linarith
end

section
/-- One unit feedback vector followed by zero separates all three readings. -/
theorem ball_separation :
  let g := fun i : ℕ => if i = 0 then (1:ℝ) else 0
  let L := fun j z => (inner ℝ (g j) z : EReal)
  let a := fun j : ℕ => Real.sqrt ((j:ℝ)+1)
  let b := fun j : ℕ => Real.sqrt (max 1 (j:ℝ))
  let η := fun i : ℕ => (Real.sqrt ((i:ℝ)+1))⁻¹
  let x := iterate (ball ℝ) η L 0
  (-1:ℝ) ∉ choices (ball ℝ).carrier (ballPenalty a) L 1 ∧
    choices (ball ℝ).carrier (ballPenalty b) L 1 = {-1} ∧
    x 1 = -1 ∧ x 2 = -1 ∧
    (-1:ℝ) ∉ choices (ball ℝ).carrier (ballPenalty b) L 2 := by
  intro g L a b η x
  have h0 := ball_calendar g 0
  have h1 := ball_calendar g 1
  have hv : dualState g 1 = -1 := by simp [dualState,g]
  have hw : dualState g 2 = -1 := by norm_num [dualState,sum_range_succ,g]
  have hc : radialClip (-1:ℝ) = -1 := clip_inside _ (by norm_num)
  have ha : choices (ball ℝ).carrier (ballPenalty a) L 1 = {-(Real.sqrt 2)⁻¹} := by
    refine h0.1.trans ?_
    rw [hv,Nat.cast_zero,zero_add,sqrt_two_clip.1]
  have hb : choices (ball ℝ).carrier (ballPenalty b) L 1 = {-1} := by
    refine h0.2.1.trans ?_
    simp only [hv,Nat.cast_zero,zero_add,Real.sqrt_one,inv_one,one_smul,hc]
  have hd : choices (ball ℝ).carrier (ballPenalty b) L 2 = {-(Real.sqrt 2)⁻¹} := by
    refine h1.2.1.trans ?_
    rw [hw,Nat.cast_one,one_add_one_eq_two,sqrt_two_clip.1]
  have hx (i) : x (i+1) = radialClip (x i - η i • g i) := (ball_osd g).2 i
  have hx0 : x 0 = 0 := (ball_osd g).1
  have hx1 : x 1 = -1 := by
    rw [hx 0,hx0]
    simp only [g,η,if_true,Nat.cast_zero,zero_add,Real.sqrt_one,inv_one,one_smul,zero_sub,hc]
  have hx2 : x 2 = -1 := by
    rw [hx 1,hx1]
    simp [g,hc]
  rw [ha,hd,mem_singleton_iff]
  exact ⟨sqrt_two_clip.2.symm,hb,hx1,hx2,sqrt_two_clip.2.symm⟩
end

end BanditRL.OnlineLearning.Leader
