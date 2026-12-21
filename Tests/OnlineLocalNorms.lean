import BanditRLProof.OnlineLocalNorms
open Set Finset BanditRL.OnlineBregman
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.LocalCanary

theorem collapsed (a : ℝ) :
    ∃ z ∈ segment ℝ a a,
      divergence splitPenalty a a = inner ℝ (a-a) (fderiv ℝ (gradient splitPenalty) z (a-a)) / 2 :=
  segment_remainder _ _ _ split_curved

theorem signed_cost (x y : ℝ) :
    inner ℝ (1:ℝ) (x-y) - divergence splitPenalty y x ≤ 1/2 := by
  obtain ⟨z,_,h⟩ := local_step _ x y 1 split_curved
  rwa [split_cost] at h

theorem exact_step :
    inner ℝ (1:ℝ) ((1:ℝ)/2-(-1/2)) - divergence splitPenalty (-1/2) (1/2) = 1/2 := by
  rw [divergence_eq_gradient _ _ _ (split_curved.1 _),(split_grad _).gradient]
  norm_num [splitPenalty]

theorem first_round (u : ℝ) :
    inner ℝ (1:ℝ) ((1:ℝ)/2-u) ≤ splitPenalty u - splitPenalty (1/2) + 1/2 := by
  let ψ : ℕ → ℝ → ℝ := fun _ => splitPenalty
  let g : ℕ → ℝ := fun _ => 1
  let x : ℕ → ℝ := fun i => if i = 0 then 1/2 else -1/2
  have hx : play Set.univ ψ (fun i z => (inner ℝ (g i) z : EReal)) x (1+1) := by
    intro i hi
    refine ⟨Set.mem_univ _,?_⟩
    intro z _
    rw [linear_objective,linear_objective,EReal.coe_le_coe_iff]
    interval_cases i
    · norm_num [x,ψ,splitPenalty]
      nlinarith [sq_nonneg (z-1/2)]
    · norm_num [x,ψ,splitPenalty,g,show ∀ a b : ℝ, inner ℝ a b = b*a from fun _ _ => rfl]
      nlinarith [sq_nonneg (z+1/2)]
  have hy : ∀ i < 1, x (i+1) ∈ mirrorChoices (ψ i) 1 (g i) (x i) := by
    intro i hi
    have h : (fun _ z => (1:ℝ)⁻¹ * splitPenalty z) = ψ := by simp [ψ]
    have he := mirror_move splitPenalty zero_lt_one g i (x i) (split_curved.1 _)
      (by rw [h]; exact hx i (by omega))
    rw [h] at he
    change x (i+1) ∈ mirrorChoices splitPenalty 1 (g i) (x i)
    rw [he]
    exact hx (i+1) (by omega)
  obtain ⟨z,w,_,h⟩ := local_regret Set.univ ψ g x (fun i => x (i+1)) 1 convex_univ
    rfl (fun _ _ => split_curved) hx hy
  have hh := h u (Set.mem_univ _)
  rw [(initial_minimum hx).csInf_eq] at hh
  simpa [x,g,ψ,split_cost] using hh

theorem zero_round (a : ℝ) :
    ∃ z w : ℕ → ℝ, ∀ i < (0:ℕ), z i ∈ segment ℝ a a ∧ w i ∈ segment ℝ a a := by
  let ψ : ℕ → ℝ → ℝ := fun _ => splitPenalty
  have hx : play {a} ψ (fun _ u => (inner ℝ (1:ℝ) u : EReal)) (fun _ => a) (0+1) := by
    intro i _
    refine ⟨by simp,?_⟩
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
  obtain ⟨z,w,h,_⟩ := local_regret {a} ψ (fun _ => 1) (fun _ => a) (fun _ => a) 0
    (convex_singleton a) rfl (by simp) hx (by simp)
  exact ⟨z,w,h⟩

end Tests.LocalCanary
