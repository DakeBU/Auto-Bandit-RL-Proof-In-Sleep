import BanditRLProof.OnlineScaledPrior

namespace Tests.OnlineScaledPriorCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy

local notation "Pair" => (![1,3] : Fin 2 → ℝ)

theorem pair_positive : ∀ i, 0 < Pair i := by
  intro i
  fin_cases i <;> norm_num

theorem first_min : ∀ i, Pair 0 ≤ Pair i := by
  intro i
  fin_cases i <;> norm_num

theorem prior_probability : scaleSeed Pair 0 ∈ nonnegativeMassSimplex 2 1 :=
  (scale_seed_valid 0 pair_positive first_min).1

theorem proportional : scaleSeed Pair 0 1 = 1/4 := by
  rw [(scale_seed_prior 0 pair_positive first_min).1 1 (by decide)]
  norm_num [Fin.sum_univ_two]

theorem seed_residual_mass : scaleSeed Pair 0 0 = 3/4 := by
  norm_num [scaleSeed,Fin.sum_univ_two]

theorem weighted_bill : (∑ i, Pair i * scaleSeed Pair 0 i) ≤ 2 := by
  simpa using scale_seed_cost 0 pair_positive first_min

theorem later_minimum :
    scaleSeed (![3,1] : Fin 2 → ℝ) 1 1 = 3/4 := by
  norm_num [scaleSeed,Fin.sum_univ_two]

theorem tied_scales (i j : Fin 2) :
    scaleSeed (fun _ : Fin 2 => 2) i j = 1/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [scaleSeed,Fin.sum_univ_two]

end Tests.OnlineScaledPriorCanary
