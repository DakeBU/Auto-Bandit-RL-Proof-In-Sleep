import BanditRLProof.OnlineQuarticWitness

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Remark 7.28.
Compare the actual and modeled first objectives and find their distinct second predictions.
-/

open Set Finset BanditRL.OnlineConvex
open scoped InnerProductSpace

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem direct_prefix_formula (z : ℝ) :
    z^2/8 + quarticPair 0 z = -1/4 + (z-1)^2/4 + (z-1)^4/8 := by
  simp only [quarticPair,if_true]
  ring

theorem direct_pair_play :
    play (Set.Icc (-1:ℝ) (5/4)) (fun _ (z : ℝ) => z^2/8) (fun i z => (quarticPair i z : EReal)) Nat.cast 2 := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · refine ⟨by norm_num [Set.mem_Icc],fun y _ => ?_⟩
    simp only [obj,Nat.cast_zero,Finset.range_zero,Finset.sum_empty,add_zero,EReal.coe_le_coe_iff]
    norm_num
    positivity
  · refine ⟨by norm_num [Set.mem_Icc],fun y _ => ?_⟩
    simp only [obj,Nat.cast_one,sum_range_one,← EReal.coe_add,EReal.coe_le_coe_iff]
    rw [direct_prefix_formula,direct_prefix_formula]
    nlinarith only [sq_nonneg (y-1),sq_nonneg ((y-1)^2)]

theorem model_prefix_formula (z : ℝ) :
    z^2/8 + quarticFeedback 0 0 * z + quarticLocal 0 0 / 2 * (0-z)^2 =
      -4/9 + 9/16 * (z-8/9)^2 := by
  norm_num [quarticFeedback,quarticLocal]
  ring

theorem different_second_decisions :
    let F := fun z : ℝ => z^2/8 + quarticPair 0 z
    let M := fun z : ℝ => z^2/8 + quarticFeedback 0 0 * z + quarticLocal 0 0 / 2 * (0-z)^2
    IsMinOn F (Set.Icc (-1:ℝ) (5/4)) 1 ∧ IsMinOn M (Set.Icc (-1:ℝ) (5/4)) (8/9) ∧
    F 1 < F (8/9) ∧ M (8/9) < M 1 := by
  intro F M
  refine ⟨?_,?_,?_,?_⟩
  · intro y _
    change F 1 ≤ F y
    dsimp only [F]
    rw [direct_prefix_formula,direct_prefix_formula]
    nlinarith only [sq_nonneg (y-1),sq_nonneg ((y-1)^2)]
  · intro y _
    change M (8/9) ≤ M y
    dsimp only [M]
    rw [model_prefix_formula,model_prefix_formula]
    nlinarith only [sq_nonneg (y-8/9)]
  · norm_num [F,quarticPair]
  · norm_num [M,quarticFeedback,quarticLocal]

end BanditRL.OnlineLearning.Leader
