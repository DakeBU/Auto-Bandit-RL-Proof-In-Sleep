import BanditRLProof.OnlineMirrorAttainment

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorAttainmentCanary

theorem real_model :
    mirrorModel (fun z : ℝ => ‖z‖) (fun z => z^2/2) Set.univ Set.univ 1 := by
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  have hj (x : ℝ) (_ : x ∈ Set.univ) (y : ℝ) (_ : y ∈ Set.univ)
      (a : ℝ) (_ : 0 < a) (_ : a < 1) :
      (a • x + (1-a) • y)^2 / 2 ≤ a * (x^2/2) + (1-a) * (y^2/2) -
        1/2 * a * (1-a) * ‖x-y‖^2 := by
    rw [Real.norm_eq_abs,sq_abs,smul_eq_mul,smul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨⟨chord_strong hp one_pos convex_univ hj,(by fun_prop),Set.univ_nonempty,
    isClosed_univ,convex_univ,Set.Subset.rfl,Or.inr (by simp)⟩,hp,one_pos,?_,hj⟩
  intro r
  have eq : {z : ℝ | restrictedPenalty Set.univ (fun z => z^2/2) z ≤ (r:EReal)} =
      {z | z^2/2 ≤ r} := by
    ext z
    rw [Set.mem_setOf_eq,restricted_eq _ _ (Set.mem_univ z),EReal.coe_le_coe_iff]
    rfl
  rw [eq]
  exact isClosed_le (by fun_prop) continuous_const

theorem one_step (g : ℝ) :
    ∃ z : ℝ, mirrorCandidates (fun y => y^2/2) Set.univ 1 g 0 = {z} := by
  obtain ⟨z,_,hz⟩ := step_ready _ _ _ _ _ real_model 0 (by simp) 1 one_pos g
  exact ⟨z,hz⟩

end Tests.OnlineMirrorAttainmentCanary
