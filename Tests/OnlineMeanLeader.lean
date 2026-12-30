import BanditRLProof.OnlineMeanLeader
import Tests.OnlineGuessingDual

namespace Tests.OnlineMeanLeaderCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineGuessingDualCanary

theorem objective_first (y : ℕ → ℝ) (z : ℝ) :
    obj 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) 0 z = ((∑ j ∈ range 0, (z-y j)^2 : ℝ) : EReal) :=
  guess_objective y 0 z

theorem objective_later (y : ℕ → ℝ) (z : ℝ) :
    obj 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) 4 z = ((∑ j ∈ range 4, (z-y j)^2 : ℝ) : EReal) :=
  guess_objective y 4 z

theorem singleton_first (y : ℕ → ℝ) (hi : 0 < 1)
    (hy : ∀ j < 1, y j ∈ (Icc (0:ℝ) 1)) :
    choices (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) 1 = {BanditRL.OnlineLearning.empiricalMean y 1} :=
  guess_choices y 1 hi hy

theorem singleton_later (y : ℕ → ℝ) (hi : 0 < 5)
    (hy : ∀ j < 5, y j ∈ (Icc (0:ℝ) 1)) :
    choices (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) 5 = {BanditRL.OnlineLearning.empiricalMean y 5} :=
  guess_choices y 5 hi hy

theorem trace_first (y : ℕ → ℝ) (hy : ∀ i < 0, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) (BanditRL.OnlineLearning.ftlPredict p y) (0+1) :=
  guess_trace y 0 hy hp

theorem trace_later (y : ℕ → ℝ) (hy : ∀ i < 4, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y) (BanditRL.OnlineLearning.ftlPredict p y) (4+1) :=
  guess_trace y 4 hy hp

theorem descent_first (y : ℕ → ℝ) (hy : ∀ i < 0, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y)
      (BanditRL.OnlineSubgradientPolicy.output BanditRL.OnlineGradientDescent.unitInterval BanditRL.OnlineSubgradientPolicy.guessSchedule (BanditRL.OnlineSubgradientPolicy.squareStream y) p BanditRL.OnlineSubgradientPolicy.observedSlope) (0+1) :=
  guess_descent y 0 hy hp

theorem descent_later (y : ℕ → ℝ) (hy : ∀ i < 5, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (BanditRL.OnlineSubgradientPolicy.squareStream y)
      (BanditRL.OnlineSubgradientPolicy.output BanditRL.OnlineGradientDescent.unitInterval BanditRL.OnlineSubgradientPolicy.guessSchedule (BanditRL.OnlineSubgradientPolicy.squareStream y) p BanditRL.OnlineSubgradientPolicy.observedSlope) (5+1) :=
  guess_descent y 5 hy hp

end Tests.OnlineMeanLeaderCanary
