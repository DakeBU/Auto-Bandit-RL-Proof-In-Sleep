import BanditRLProof.OnlineGuessingEstimates

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 4.10, pp. 13–14, 19–20 and 37–38.
A derived two-round illustration of Remark 4.10. Given the same data, initial point and gradient rule, the smaller numerical bound accompanies the larger realized regret.
-/

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def switchPair (t : ℕ) : ℝ :=
  if t = 0 then 1 else 0

theorem pair_feasible (t : ℕ) :
    switchPair t ∈ Icc (0:ℝ) 1 := by
  unfold switchPair
  split <;> norm_num

theorem pair_log :
    squaredBestRegret switchPair (output unitInterval guessSchedule
      (squareStream switchPair) 0 observedSlope) 2 = 3/2 := by
  rw [squaredBestRegret_eq_comparatorRegret _ _ 2 (fun i _ => pair_feasible i)]
  have h : output unitInterval guessSchedule (squareStream switchPair) 0 observedSlope 1 = 1 := by
    change output unitInterval guessSchedule (squareStream switchPair) 0 observedSlope (0+1) = _
    rw [square_clamp]
    norm_num [output_zero,switchPair,guessSchedule]
  norm_num [comparatorRegret,empiricalMean,Finset.sum_range_succ,h,output_zero,switchPair]

theorem pair_root :
    squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
      (squareStream switchPair) 0 observedSlope) 2 = 17/18 := by
  rw [squaredBestRegret_eq_comparatorRegret _ _ 2 (fun i _ => pair_feasible i)]
  have h : output unitInterval (rootSchedule 3) (squareStream switchPair) 0 observedSlope 1 = 2/3 := by
    change output unitInterval (rootSchedule 3) (squareStream switchPair) 0 observedSlope (0+1) = _
    rw [square_clamp]
    norm_num [output_zero,switchPair,rootSchedule]
  norm_num [comparatorRegret,empiricalMean,Finset.sum_range_succ,h,output_zero,switchPair]

theorem remark_4_10 :
    logEstimate 2 3 2 < rootEstimate 1 3 2 ∧
    squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
      (squareStream switchPair) 0 observedSlope) 2 <
    squaredBestRegret switchPair (output unitInterval guessSchedule
      (squareStream switchPair) 0 observedSlope) 2 ∧
    squaredBestRegret switchPair (output unitInterval guessSchedule
      (squareStream switchPair) 0 observedSlope) 2 ≤ logEstimate 2 3 2 ∧
    squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
      (squareStream switchPair) 0 observedSlope) 2 ≤ rootEstimate 1 3 2 := by
  refine ⟨pair_order,?_,two_guarantees switchPair 0 (by norm_num) 2 (by decide)
    (fun t _ => pair_feasible t) 3 le_rfl⟩
  rw [pair_log,pair_root]
  norm_num

end BanditRL.OnlineSubgradientPolicy
