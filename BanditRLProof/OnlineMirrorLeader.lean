import BanditRLProof.OnlineBallLeader
/-!
Orabona v10, Section 7.3.1 and Example 7.13 (printed p. 107).
Compare minimizer paths for one real potential on the entire space.
Solve the quadratic case and illustrate Remark 7.14 with a shifted center.
-/

open Set Finset BanditRL.OnlineBregman
noncomputable section
namespace BanditRL.OnlineLearning.Leader

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global minimizers of a linear cost plus the Bregman expression at x. -/
def mirrorChoices (ψ : E → ℝ) (η : ℝ) (g x : E) : Set E :=
  {z | IsMinOn (fun u => inner ℝ (η • g) u + divergence ψ u x) Set.univ z}

/-- An initial global minimizer followed by one mirror move per observed feedback. -/
def mirrorPath (ψ : E → ℝ) (η : ℝ) (g x : ℕ → E) (T : ℕ) : Prop :=
  IsMinOn ψ Set.univ (x 0) ∧ ∀ i < T, x (i+1) ∈ mirrorChoices ψ η (g i) (x i)

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem scaled_choice (ψ : E → ℝ) {η : ℝ} (hη : 0 < η) (g : ℕ → E) (i : ℕ) (x : E) :
    x ∈ choices Set.univ (fun _ u => η⁻¹ * ψ u)
      (fun j u => (inner ℝ (g j) u : EReal)) i ↔
      IsMinOn (fun z => ψ z - inner ℝ (η • dualState g i) z) Set.univ x := by
  have h (z : E) : obj (fun _ u => η⁻¹ * ψ u)
      (fun j u => (inner ℝ (g j) u : EReal)) i z =
      ((η⁻¹ * (ψ z - inner ℝ (η • dualState g i) z) : ℝ) : EReal) := by
    rw [linear_objective,dualState,real_inner_smul_left,inner_neg_left,sum_inner]
    congr 1
    field_simp
    ring
  constructor
  · intro hx z hz
    have he := hx.2 z hz
    rwa [h,h,EReal.coe_le_coe_iff,mul_le_mul_iff_right₀ (inv_pos.mpr hη)] at he
  · intro hx
    refine ⟨Set.mem_univ _,?_⟩
    intro z hz
    rw [h,h,EReal.coe_le_coe_iff,mul_le_mul_iff_right₀ (inv_pos.mpr hη)]
    exact hx hz

theorem leader_gradient (ψ : E → ℝ) {η : ℝ} (hη : 0 < η) (g : ℕ → E) (i : ℕ) (x : E)
    (hd : DifferentiableAt ℝ ψ x)
    (hx : x ∈ choices Set.univ (fun _ u => η⁻¹ * ψ u)
      (fun j u => (inner ℝ (g j) u : EReal)) i) :
    gradient ψ x = η • dualState g i := by
  have hm := (scaled_choice ψ hη g i x).mp hx
  have h := hm.isLocalMin (Filter.univ_mem)
  let L := InnerProductSpace.toDual ℝ E
  have hz := h.hasFDerivAt_eq_zero
    (hd.hasFDerivAt.sub (L (η • dualState g i)).hasFDerivAt)
  exact L.injective (by rw [show L (gradient ψ x) = fderiv ℝ ψ x from
    (L.apply_symm_apply _)] ; exact sub_eq_zero.mp hz)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem update_state (g : ℕ → E) (i : ℕ) :
    dualState g (i+1) = dualState g i - g i := by
  rw [dualState,dualState,sum_range_succ]
  abel
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem mirror_move (ψ : E → ℝ) {η : ℝ} (hη : 0 < η) (g : ℕ → E) (i : ℕ) (x : E)
    (hd : DifferentiableAt ℝ ψ x)
    (hx : x ∈ choices Set.univ (fun _ u => η⁻¹ * ψ u)
      (fun j u => (inner ℝ (g j) u : EReal)) i) :
    mirrorChoices ψ η (g i) x =
      choices Set.univ (fun _ u => η⁻¹ * ψ u) (fun j u => (inner ℝ (g j) u : EReal)) (i+1) := by
  have h (z : E) : inner ℝ (η • g i) z + divergence ψ z x =
      ψ z - inner ℝ (η • dualState g (i+1)) z +
      (inner ℝ (η • dualState g i) x - ψ x) := by
    rw [divergence_eq_gradient ψ z x hd,leader_gradient ψ hη g i x hd hx,
      update_state,smul_sub,inner_sub_left,inner_sub_right]
    ring
  ext z
  rw [scaled_choice ψ hη g]
  simp only [mirrorChoices,Set.mem_setOf_eq,isMinOn_iff,h,add_le_add_iff_right]

omit [FiniteDimensional ℝ E] in
theorem mirror_init (ψ : E → ℝ) {η : ℝ} (hη : 0 < η) (g : ℕ → E) (x : E) :
    x ∈ choices Set.univ (fun _ u => η⁻¹ * ψ u)
      (fun j u => (inner ℝ (g j) u : EReal)) 0 ↔ IsMinOn ψ Set.univ x := by
  rw [scaled_choice ψ hη g]
  simp [dualState]

theorem same_paths :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (η : ℝ) (g x : ℕ → E) (T : ℕ), 0 < η →
    (∀ i ≤ T, DifferentiableAt ℝ ψ (x i)) →
    (mirrorPath ψ η g x T ↔
      play Set.univ (fun _ u => η⁻¹ * ψ u) (fun j u => (inner ℝ (g j) u : EReal)) x (T+1)) := by
  intro E _ _ _ ψ η g x T hη hd
  constructor
  · rintro ⟨hi,hs⟩ i h
    induction i with
    | zero => exact (mirror_init ψ hη g _).mpr hi
    | succ i ih =>
      rw [← mirror_move ψ hη g i (x i) (hd _ (by omega)) (ih (by omega))]
      exact hs i (by omega)
  · intro hx
    refine ⟨(mirror_init ψ hη g _).mp (hx 0 (by omega)),?_⟩
    intro i hi
    rw [mirror_move ψ hη g i _ (hd i hi.le) (hx i (by omega))]
    exact hx _ (by omega)

theorem common_gradient :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (η : ℝ) (g x y : ℕ → E) (T : ℕ), 0 < η →
    (∀ i ≤ T, DifferentiableAt ℝ ψ (x i) ∧ DifferentiableAt ℝ ψ (y i)) →
    Function.Injective (gradient ψ) → mirrorPath ψ η g x T →
    play Set.univ (fun _ u => η⁻¹ * ψ u) (fun j u => (inner ℝ (g j) u : EReal)) y (T+1) →
    ∀ i ≤ T, gradient ψ (x i) = η • dualState g i ∧ x i = y i := by
  intro E _ _ _ ψ η g x y T hη hd hinj hx hy i hi
  have hp := (same_paths ψ η g x T hη (fun j hj => (hd j hj).1)).mp hx
  have eq := leader_gradient ψ hη g i _ (hd i hi).1 (hp i (by omega))
  exact ⟨eq,hinj (eq.trans (leader_gradient ψ hη g i _ (hd i hi).2 (hy i (by omega))).symm)⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem quadratic_leaders {η : ℝ} (hη : 0 < η) (g : ℕ → E) (i : ℕ) :
    choices Set.univ (ballPenalty (fun _ => η⁻¹))
      (fun j z => (inner ℝ (g j) z : EReal)) i = {η • dualState g i} := by
  have h (z y : E) := ball_order (fun _ => η⁻¹) g i (inv_pos.mpr hη) z y
  simp only [inv_inv] at h
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    have he := (h z _).mp (hz.2 (η • dualState g i) (Set.mem_univ _))
    exact (sub_eq_zero.mp (by simpa using he : η • dualState g i - z = 0)).symm
  · rintro rfl
    exact ⟨Set.mem_univ _,fun y _ => (h _ y).mpr (by simp)⟩

theorem half_gradient (x : E) : HasGradientAt (fun z : E => ‖z‖^2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2:ℝ)⁻¹ using 1
  · funext z
    ring
  · ext y
    simp [two_smul]
    ring

theorem mirror_square (η : ℝ) (x v z : E) :
    inner ℝ (η • v) z + divergence (fun u => ‖u‖^2 / 2) z x =
      ‖x - η • v - z‖^2 / 2 + (‖x‖^2 - ‖x - η • v‖^2) / 2 := by
  rw [divergence,(half_gradient x).fderiv_apply,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real (x - η • v) z,inner_sub_left]
  ring

theorem mirror_single (η : ℝ) (x v : E) :
    mirrorChoices (fun z => ‖z‖^2 / 2) η v x = {x - η • v} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    have hm : IsMinOn (fun u => inner ℝ (η • v) u + divergence (fun y => ‖y‖^2 / 2) u x)
        Set.univ z := hz
    have h := isMinOn_iff.mp hm _ (Set.mem_univ (x - η • v))
    rw [mirror_square,mirror_square,sub_self,norm_zero,add_le_add_iff_right] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - η • v - z)] :
      ‖x - η • v - z‖ = 0))).symm
  · rintro rfl
    rw [mirrorChoices,Set.mem_setOf_eq,isMinOn_iff]
    intro u _
    rw [mirror_square,mirror_square,sub_self,norm_zero,add_le_add_iff_right]
    norm_num
    positivity
end

section
theorem quadratic_paths :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (η : ℝ) (g : ℕ → E), 0 < η →
    (∀ i, choices Set.univ (ballPenalty (fun _ => η⁻¹))
      (fun j z => (inner ℝ (g j) z : EReal)) i = {η • dualState g i}) ∧
    (∀ x v : E, mirrorChoices (fun z => ‖z‖^2 / 2) η v x = {x - η • v}) ∧
    (∀ T, mirrorPath (fun z => ‖z‖^2 / 2) η g (fun i => η • dualState g i) T) := by
  intro E _ _ _ η g hη
  refine ⟨quadratic_leaders hη g,mirror_single η,?_⟩
  intro T
  constructor
  · rw [isMinOn_iff]
    intro u _
    simp [dualState]
    positivity
  · intro i _
    simp only [mirror_single,Set.mem_singleton_iff,update_state,smul_sub]

theorem shift_failure :
    ∃ φ : ℕ → ℝ → ℝ, φ 0 = (fun z => ‖z‖^2 / 2) ∧
    φ 1 = (fun z => ‖z-1‖^2 / 2) ∧
    (¬ ∃ c d : ℝ, ∀ z, φ 1 z = c * φ 0 z + d) ∧
    choices Set.univ φ (fun _ _ => 0) 0 = {0} ∧
    choices Set.univ φ (fun _ _ => 0) 1 = {1} ∧
    ∀ η : ℝ, 0 < η → mirrorChoices (fun z : ℝ => ‖z‖^2 / 2) η 0 0 = {0} := by
  let a : ℕ → ℝ := fun i => if i = 0 then 0 else 1
  let φ : ℕ → ℝ → ℝ := fun i z => ‖z - a i‖^2 / 2
  have h (i : ℕ) : choices Set.univ φ (fun _ _ => 0) i = {a i} := by
    ext z
    simp only [choices,obj,Finset.sum_const_zero,add_zero,EReal.coe_le_coe_iff,
      Set.mem_setOf_eq,Set.mem_univ,true_and,Set.mem_singleton_iff,φ]
    constructor
    · intro hz
      have hh := hz (a i) trivial
      rw [sub_self,norm_zero] at hh
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z-a i)] :
        ‖z - a i‖ = 0))
    · rintro rfl u _
      rw [sub_self,norm_zero]
      norm_num
      positivity
  refine ⟨φ,by simp [φ,a],by simp [φ,a],?_,h 0,h 1,?_⟩
  · rintro ⟨c,d,he⟩
    have h₁ := he 1
    have h₂ := he (-1)
    norm_num [φ,a,Real.norm_eq_abs] at h₁ h₂
    linarith
  · intro η _
    rw [mirror_single,smul_zero,sub_zero]
end

end BanditRL.OnlineLearning.Leader
