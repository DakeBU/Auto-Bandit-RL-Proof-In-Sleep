import BanditRLProof.OnlineMirrorLeader

/-!
Orabona, arXiv 1912.13213v10, Equations (6.2) and (6.3) and Example 6.5, pp. 62–65. Complete the square
for the full solution sets of the three positively penalized objectives.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader

noncomputable section

namespace BanditRL.OnlineConvex

theorem half_square_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x y : E) :
    divergence (fun z => ‖z‖^2 / 2) x y = ‖x-y‖^2 / 2 := by
  rw [divergence,(half_gradient y).fderiv_apply,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm x y,norm_sub_sq_real]
  ring

theorem square_step :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    let ψ := fun z : E => ‖z‖^2 / 2
    (∀ x y : E, divergence ψ x y = ‖x-y‖^2 / 2) ∧
    ∀ (V : Set E), V.Nonempty → IsClosed V → Convex ℝ V →
    ∀ (x g : E) (c η : ℝ), 0 < η →
      let u := x - η • g
      let P := {z | z ∈ V ∧ ∀ y ∈ V, ‖u-z‖ ≤ ‖u-y‖}
      (∃! z, z ∈ P) ∧
      {z | z ∈ V ∧ IsMinOn
        (fun y => c + inner ℝ g (y-x) + (1/(2*η)) * ‖x-y‖^2) V z} = P ∧
      {z | z ∈ V ∧ IsMinOn
        (fun y => inner ℝ g y + (1/(2*η)) * ‖x-y‖^2) V z} = P ∧
      {z | z ∈ V ∧ IsMinOn
        (fun y => inner ℝ g y + (1/η) * divergence ψ y x) V z} = P := by
  intro E inst ip fd ψ
  refine ⟨half_square_gap,?_⟩
  intro V hn hc hv x g c η hη u P
  let D : BanditRL.OnlineGradientDescent.Domain E := ⟨V,hn,hc,hv⟩
  let w := BanditRL.OnlineGradientDescent.project D u
  have near (z : E) : z ∈ P ↔ z = w := nearest_iff D u z
  let F := fun y => inner ℝ g y + (1/(2*η)) * ‖x-y‖^2
  have eq (y : E) :
      2*η * F y = ‖u-y‖^2 + (‖x‖^2 - ‖u‖^2) := by
    have h := mirror_square η x g y
    rw [half_square_gap,norm_sub_rev y x,real_inner_smul_left] at h
    dsimp [F,u]
    field_simp
    linarith only [h]
  have hp : 0 < 2 * η := by positivity
  have order (z y : E) : F z ≤ F y ↔ ‖u-z‖ ≤ ‖u-y‖ := by
    rw [← mul_le_mul_iff_right₀ hp,eq,eq,add_le_add_iff_right,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have same (L : E → ℝ) (a : ℝ) (h : ∀ y, L y = F y + a) :
      {z | z ∈ V ∧ IsMinOn L V z} = P := by
    ext z
    have cmp (y : E) : L z ≤ L y ↔ ‖u-z‖ ≤ ‖u-y‖ := by
      rw [h,h,add_le_add_iff_right,order]
    exact and_congr_right fun _ => ⟨fun h y hy => (cmp y).mp (h hy),
      fun h y hy => (cmp y).mpr (h y hy)⟩
  refine ⟨⟨w,(near w).mpr rfl,fun z hz => (near z).mp hz⟩,same _ (c-inner ℝ g x) ?_,
    same _ 0 (fun _ => (add_zero _).symm),same _ 0 ?_⟩
  · intro y
    dsimp [F]
    rw [inner_sub_right]
    ring
  · intro y
    dsimp [F,ψ]
    rw [half_square_gap,norm_sub_rev y x]
    ring

end BanditRL.OnlineConvex
