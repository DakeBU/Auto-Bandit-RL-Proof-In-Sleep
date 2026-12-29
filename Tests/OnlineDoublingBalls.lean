import BanditRLProof.OnlineDoublingBalls

namespace Tests.OnlineDoublingBallsCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal

local notation "PairScale" => (fun i : Fin 2 => (1:ℝ) * gridRadius 1 (Fin.val i))
local notation "PastEmpty" => (fun (_ : ℕ) (_ : ℝ) => (0:EReal))

theorem pair_scale_first : PairScale 0 = 1 := by norm_num [gridRadius]

theorem pair_scale_second : PairScale 1 = 2 := by norm_num [gridRadius]

theorem pair_min_scale : (∀ i, 0 < PairScale i) ∧ ∀ i, PairScale 0 ≤ PairScale i := by
  simpa using doubling_min 1 (R := 1) (L := 1) zero_lt_one zero_lt_one

theorem pair_empty_run :
    doublingRun 1 zero_lt_one 1 (fun _ : Fin 2 => 1) (1/6) PastEmpty
      (fun _ => scaleSeed PairScale 0) 0 0 0 := by
  refine ⟨fun _ => ⟨rfl,fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩,?_,?_⟩
  · simp
  · exact fun _ ht => False.elim (Nat.not_lt_zero _ ht)

theorem pair_start_second : scaleSeed PairScale 0 1 = 1/3 := by
  have h := (doubling_start _ zero_lt_one pair_empty_run).1 1 (by decide)
  change scaleSeed PairScale 0 1 = (PairScale 0 / PairScale 1) *
    (PairScale 1 / ∑ i : Fin 2, PairScale i) at h
  rw [Fin.sum_univ_two] at h
  norm_num [gridRadius] at h ⊢
  exact h

theorem pair_start_first : scaleSeed PairScale 0 0 = 2/3 := by
  have h := (doubling_probability _ zero_lt_one pair_empty_run 0 le_rfl).1.2
  rw [Fin.sum_univ_two] at h
  change scaleSeed PairScale 0 0 + scaleSeed PairScale 0 1 = 1 at h
  linarith only [h,pair_start_second]

end Tests.OnlineDoublingBallsCanary
