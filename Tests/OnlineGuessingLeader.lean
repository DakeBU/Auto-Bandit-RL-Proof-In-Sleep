import BanditRLProof.OnlineGuessingLeader
import Tests.OnlineGuessingDual
import Tests.OnlineMeanLeader

namespace Tests.OnlineGuessingLeaderCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineGuessingDualCanary
open Tests.OnlineMeanLeaderCanary

theorem charge_first (y : ℕ → ℝ) (p : ℝ) :
    1/2 * (‖guessDual y 0 p‖^2 / (∑ _j ∈ range (0+1), (2:ℝ))) =
      (p-y 0)^2 / (((0:ℕ):ℝ)+1) :=
  guess_charge y 0 p

theorem charge_later (y : ℕ → ℝ) (p : ℝ) :
    1/2 * (‖guessDual y 5 p‖^2 / (∑ _j ∈ range (5+1), (2:ℝ))) =
      (p-y 5)^2 / (((5:ℕ):ℝ)+1) :=
  guess_charge y 5 p

theorem adaptive_first (y : ℕ → ℝ) {x : ℕ → ℝ}
    (hx : play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 0) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) x u 0 ≤
      ∑ i ∈ range 0, (x i-y i)^2 / ((i:ℝ)+1) :=
  guess_adaptive y 0 hx hu

theorem adaptive_later (y : ℕ → ℝ) {x : ℕ → ℝ}
    (hx : play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 5) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) x u 5 ≤
      ∑ i ∈ range 5, (x i-y i)^2 / ((i:ℝ)+1) :=
  guess_adaptive y 5 hx hu

theorem logarithm_first (y : ℕ → ℝ) (hy : ∀ i < 1, y i ∈ (Icc (0:ℝ) 1))
    {x : ℕ → ℝ} (hx : play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 1) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) x u 1 ≤ 1 + Real.log (1:ℕ) :=
  guess_log y 1 hy hx hu

theorem logarithm_later (y : ℕ → ℝ) (hy : ∀ i < 4, y i ∈ (Icc (0:ℝ) 1))
    {x : ℕ → ℝ} (hx : play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 4) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) x u 4 ≤ 1 + Real.log (4:ℕ) :=
  guess_log y 4 hy hx hu

theorem example_first (y : ℕ → ℝ) (hT : 0 < 1)
    (hy : ∀ i < 1, y i ∈ (Icc (0:ℝ) 1)) {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) (BanditRL.OnlineLearning.ftlPredict p y) 1 ∧
    BanditRL.OnlineLearning.squaredBestRegret y (BanditRL.OnlineLearning.ftlPredict p y) 1 ≤ 1 + Real.log (1:ℕ) ∧
    ∀ x, play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 1 → BanditRL.OnlineLearning.squaredBestRegret y x 1 ≤ 1 + Real.log (1:ℕ) :=
  example_7_26 y 1 hT hy hp

theorem example_later (y : ℕ → ℝ) (hT : 0 < 6)
    (hy : ∀ i < 6, y i ∈ (Icc (0:ℝ) 1)) {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) (BanditRL.OnlineLearning.ftlPredict p y) 6 ∧
    BanditRL.OnlineLearning.squaredBestRegret y (BanditRL.OnlineLearning.ftlPredict p y) 6 ≤ 1 + Real.log (6:ℕ) ∧
    ∀ x, play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) x 6 → BanditRL.OnlineLearning.squaredBestRegret y x 6 ≤ 1 + Real.log (6:ℕ) :=
  example_7_26 y 6 hT hy hp

end Tests.OnlineGuessingLeaderCanary
