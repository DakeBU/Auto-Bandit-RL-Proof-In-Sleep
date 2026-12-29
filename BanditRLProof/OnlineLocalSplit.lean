import BanditRLProof.OnlineMirrorLeader
/-!
Orabona v10, Lemma 7.15 (printed pp. 108-109).
The stated assumptions of Lemma 7.1 permit a closed nonconvex set.
A one-round example violates the bound for all pairs of intermediate points.
-/

open Set Finset BanditRL.OnlineBregman
noncomputable section
namespace BanditRL.OnlineLearning.Leader

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A differentiable real potential with differentiable gradient and symmetric positive definite Hessian everywhere. -/
def curved (ψ : E → ℝ) : Prop :=
  Differentiable ℝ ψ ∧ Differentiable ℝ (gradient ψ) ∧
    ∀ z, let H := fderiv ℝ (gradient ψ) z
         (∀ u v, inner ℝ (H u) v = inner ℝ u (H v)) ∧
         ∀ u, u ≠ 0 → 0 < inner ℝ u (H u)

/-- Half the inverse Hessian quadratic form at the indicated point. Use with a positive definite Hessian. -/
def localCost (ψ : E → ℝ) (g z : E) : ℝ :=
  inner ℝ g ((fderiv ℝ (gradient ψ) z).inverse g) / 2

end

/-- A shifted quadratic separating the two decisions on a disconnected feasible set. -/
def splitPenalty (z : ℝ) : ℝ := z^2 / 2 - z / 2

section
theorem split_grad (z : ℝ) : HasGradientAt splitPenalty (z - 1/2) z := by
  apply HasDerivAt.hasGradientAt'
  convert (((hasDerivAt_id' z).pow 2).div_const 2).sub ((hasDerivAt_id' z).div_const 2) using 1
  norm_num

theorem split_hessian (z : ℝ) :
    HasFDerivAt (gradient splitPenalty) (ContinuousLinearMap.id ℝ ℝ) z := by
  rw [show gradient splitPenalty = fun u => u - 1/2 from funext (fun u => (split_grad u).gradient)]
  exact (hasFDerivAt_id z).sub_const _

theorem split_curved : curved splitPenalty := by
  refine ⟨fun z => (split_grad z).differentiableAt,fun z => (split_hessian z).differentiableAt,?_⟩
  intro z
  rw [(split_hessian z).fderiv]
  refine ⟨fun _ _ => rfl,?_⟩
  intro u hu
  simpa [real_inner_self_eq_norm_sq] using (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))

theorem split_cost (z : ℝ) : localCost splitPenalty 1 z = 1/2 := by
  rw [localCost,(split_hessian z).fderiv]
  simp [ContinuousLinearMap.inverse_id]
end

section
theorem split_domain :
    IsClosed ({-1,1} : Set ℝ) ∧ ({-1,1} : Set ℝ).Nonempty ∧ ¬ Convex ℝ ({-1,1} : Set ℝ) := by
  refine ⟨(Set.finite_singleton (1:ℝ)).insert (-1) |>.isClosed,⟨1,by simp⟩,?_⟩
  intro hc
  have h := hc (show (-1 : ℝ) ∈ ({-1,1} : Set ℝ) by simp)
    (show (1:ℝ) ∈ ({-1,1} : Set ℝ) by simp)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at h

theorem split_first :
    choices ({-1,1} : Set ℝ) (fun _ => splitPenalty)
      (fun _ z => (inner ℝ (1:ℝ) z : EReal)) 0 = {1} := by
  ext z
  simp only [choices,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,
    linear_objective (fun _ => splitPenalty) (fun _ => (1:ℝ)),EReal.coe_le_coe_iff]
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · have hh := h 1 (by simp)
      norm_num [splitPenalty] at hh
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl,?_⟩
    rintro u (rfl|rfl) <;> norm_num [splitPenalty]

theorem split_last :
    choices ({-1,1} : Set ℝ) (fun _ => splitPenalty)
      (fun _ z => (inner ℝ (1:ℝ) z : EReal)) 1 = {-1} := by
  ext z
  simp only [choices,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,
    linear_objective (fun _ => splitPenalty) (fun _ => (1:ℝ)),EReal.coe_le_coe_iff]
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · rfl
    · have hh := h (-1) (by simp)
      norm_num [splitPenalty] at hh
  · rintro rfl
    refine ⟨Or.inl rfl,?_⟩
    rintro u (rfl|rfl) <;> norm_num [splitPenalty]
end

section
theorem split_square (u : ℝ) :
    inner ℝ ((1:ℝ) • (1:ℝ)) u + divergence splitPenalty u 1 = (u^2+1)/2 := by
  rw [divergence_eq_gradient _ _ _ (split_curved.1 1),(split_grad 1).gradient]
  simp [splitPenalty,show ∀ x y : ℝ, inner ℝ x y = y*x from fun _ _ => rfl]
  ring

theorem split_mirror : mirrorChoices splitPenalty 1 1 1 = {0} := by
  ext z
  rw [Set.mem_singleton_iff,mirrorChoices,Set.mem_setOf_eq,isMinOn_iff]
  constructor
  · intro hz
    have h := hz 0 (Set.mem_univ _)
    rw [split_square,split_square] at h
    nlinarith
  · rintro rfl u _
    rw [split_square,split_square]
    nlinarith [sq_nonneg u]

theorem split_play :
    play ({-1,1} : Set ℝ) (fun _ => splitPenalty) (fun _ z => (inner ℝ (1:ℝ) z : EReal))
      (fun i => if i = 0 then 1 else -1) 2 := by
  intro i hi
  interval_cases i
  · rw [split_first]; simp
  · rw [split_last]; simp

theorem split_failure :
  let V : Set ℝ := {-1,1}
  let ψ := splitPenalty
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else -1
  IsClosed V ∧ V.Nonempty ∧ ¬ Convex ℝ V ∧ curved ψ ∧
    play V (fun _ => ψ) (fun _ z => (inner ℝ (1:ℝ) z : EReal)) x 2 ∧
    choices V (fun _ => ψ) (fun _ z => (inner ℝ (1:ℝ) z : EReal)) 0 = {1} ∧
    choices V (fun _ => ψ) (fun _ z => (inner ℝ (1:ℝ) z : EReal)) 1 = {-1} ∧
    mirrorChoices ψ 1 1 (x 0) = {0} ∧
    IsLeast (ψ '' V) (ψ (x 0)) ∧ (-1 : ℝ) ∈ V ∧
    inner ℝ (gradient ψ (x 0)) (x 1 - x 0) < 0 ∧
    ∀ z ∈ segment ℝ (x 0) (x 1), ∀ w ∈ segment ℝ (x 0) 0,
      ψ (-1) - ψ (x 0) + min (localCost ψ 1 z) (localCost ψ 1 w) <
      inner ℝ (1:ℝ) (x 0 - (-1)) := by
  intro V ψ x
  refine ⟨split_domain.1,split_domain.2.1,split_domain.2.2,split_curved,
    split_play,split_first,split_last,split_mirror,?_,by simp [V],?_,?_⟩
  · exact initial_minimum (T := 1) (g := fun _ => (1:ℝ)) (x := x)
      (ψ := fun _ => ψ) split_play
  · change inner ℝ (gradient splitPenalty 1) ((-1:ℝ)-1) < 0
    rw [(split_grad 1).gradient]
    norm_num [show ∀ x y : ℝ, inner ℝ x y = y*x from fun _ _ => rfl]
  · intro z _ w _
    change splitPenalty (-1) - splitPenalty 1 +
      min (localCost splitPenalty 1 z) (localCost splitPenalty 1 w) <
        inner ℝ (1:ℝ) ((1:ℝ)-(-1))
    rw [split_cost,split_cost]
    norm_num [splitPenalty,show ∀ x y : ℝ, inner ℝ x y = y*x from fun _ _ => rfl]
end

end BanditRL.OnlineLearning.Leader
