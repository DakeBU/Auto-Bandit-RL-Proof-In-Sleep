import BanditRLProof.OnlineExpertVertex

namespace Tests.OnlineExpertVertexCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning BanditRL.OnlineExperts

local notation "Bias" => (![1/4,3/4] : Fin 2 → ℝ)
local notation "MixedFees" => (![-1,3] : Fin 2 → ℝ)

theorem bias_is_probability : Bias ∈ nonnegativeMassSimplex 2 1 := by
  constructor
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]

theorem first_cost :
    (∑ j, MixedFees j * massSimplexVertex 1 (0 : Fin 2) j) = -1 :=
  (expert_vertex MixedFees 0).2

theorem alternate_cost :
    comparatorRegret (fun _ v => ∑ k, MixedFees k * v k)
      (fun _ => massSimplexVertex 1 (1 : Fin 2)) (massSimplexVertex 1 0) 2 = 8 := by
  rw [expert_vertex_regret (fun _ => MixedFees) (fun _ => 1) 0 2]
  norm_num [sum_range_succ]

theorem negative_regret (T : ℕ) :
    comparatorRegret (fun _ v => ∑ k, MixedFees k * v k)
      (fun _ => massSimplexVertex 1 (0 : Fin 2)) (massSimplexVertex 1 1) T =
    -(T:ℝ) * 4 := by
  rw [expert_vertex_regret (fun _ => MixedFees) (fun _ => 0) 1 T]
  norm_num

theorem weighted_difference :
    (∑ j, Bias j * (MixedFees j - MixedFees 0)) = 3 := by
  rw [expert_average bias_is_probability]
  norm_num [Fin.sum_univ_two]

theorem sees_current_draw :
    let x := (![1/2,1/2] : Fin 2 → ℝ)
    let g := fun a : Fin 2 => massSimplexVertex 1 a
    (∑ a, x a * (g a a - g a 0)) >
      ∑ a, x a * ((∑ j, g a j * x j) - g a 0) := by
  norm_num [Fin.sum_univ_two,massSimplexVertex,Pi.single_apply]

end Tests.OnlineExpertVertexCanary
