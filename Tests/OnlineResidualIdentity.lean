import BanditRLProof.OnlineResidualIdentity
import Tests.OnlineGuessingDual
import Tests.OnlineMeanLeader
import Tests.OnlineGuessingLeader

namespace Tests.OnlineResidualIdentityCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open Tests.OnlineGuessingDualCanary
open Tests.OnlineMeanLeaderCanary
open Tests.OnlineGuessingLeaderCanary

theorem increment_first (y : ℕ → ℝ) (p : ℝ) :
    (∑ j ∈ range (0+1), (BanditRL.OnlineLearning.empiricalMean y (0+1)-y j)^2) =
      (∑ j ∈ range 0, (BanditRL.OnlineLearning.empiricalMean y 0-y j)^2) +
        ((0:ℕ):ℝ) / (((0:ℕ):ℝ)+1) * (BanditRL.OnlineLearning.ftlPredict p y 0-y 0)^2 :=
  residual_step y 0 p

theorem increment_later (y : ℕ → ℝ) (p : ℝ) :
    (∑ j ∈ range (4+1), (BanditRL.OnlineLearning.empiricalMean y (4+1)-y j)^2) =
      (∑ j ∈ range 4, (BanditRL.OnlineLearning.empiricalMean y 4-y j)^2) +
        ((4:ℕ):ℝ) / (((4:ℕ):ℝ)+1) * (BanditRL.OnlineLearning.ftlPredict p y 4-y 4)^2 :=
  residual_step y 4 p

theorem accumulated_first (y : ℕ → ℝ) (p : ℝ) :
    (∑ i ∈ range 0, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2) -
      (∑ i ∈ range 0, (BanditRL.OnlineLearning.empiricalMean y 0-y i)^2) =
        ∑ i ∈ range 0, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1) :=
  residual_sum y 0 p

theorem accumulated_later (y : ℕ → ℝ) (p : ℝ) :
    (∑ i ∈ range 6, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2) -
      (∑ i ∈ range 6, (BanditRL.OnlineLearning.empiricalMean y 6-y i)^2) =
        ∑ i ∈ range 6, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1) :=
  residual_sum y 6 p

theorem matched_first (y : ℕ → ℝ) (hy : ∀ i < 0, y i ∈ (Icc (0:ℝ) 1)) (p : ℝ) :
    BanditRL.OnlineLearning.squaredBestRegret y (BanditRL.OnlineLearning.ftlPredict p y) 0 =
      ∑ i ∈ range 0, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1) :=
  residual_best y 0 hy p

theorem matched_later (y : ℕ → ℝ) (hy : ∀ i < 6, y i ∈ (Icc (0:ℝ) 1)) (p : ℝ) :
    BanditRL.OnlineLearning.squaredBestRegret y (BanditRL.OnlineLearning.ftlPredict p y) 6 =
      ∑ i ∈ range 6, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1) :=
  residual_best y 6 hy p

theorem compared_first (y : ℕ → ℝ) (p u : ℝ) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) (BanditRL.OnlineLearning.ftlPredict p y) u 0 =
      (∑ i ∈ range 0, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1)) -
        ((0:ℕ):ℝ) * (u-BanditRL.OnlineLearning.empiricalMean y 0)^2 :=
  residual_comparator y 0 p u

theorem compared_later (y : ℕ → ℝ) (p u : ℝ) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (z-y i)^2) (BanditRL.OnlineLearning.ftlPredict p y) u 5 =
      (∑ i ∈ range 5, (BanditRL.OnlineLearning.ftlPredict p y i-y i)^2 / ((i:ℝ)+1)) -
        ((5:ℕ):ℝ) * (u-BanditRL.OnlineLearning.empiricalMean y 5)^2 :=
  residual_comparator y 5 p u

end Tests.OnlineResidualIdentityCanary
