import BanditRLProof.OnlineGuessingDual

namespace Tests.OnlineGuessingDualCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader

theorem support_first (y : ℕ → ℝ) (p z : ℝ) :
    BanditRL.OnlineSubgradientPolicy.squareStream y 0 p + (guessDual y 0 p (z-p) : EReal) ≤ BanditRL.OnlineSubgradientPolicy.squareStream y 0 z :=
  guess_support y 0 p z

theorem support_later (y : ℕ → ℝ) (p z : ℝ) :
    BanditRL.OnlineSubgradientPolicy.squareStream y 3 p + (guessDual y 3 p (z-p) : EReal) ≤ BanditRL.OnlineSubgradientPolicy.squareStream y 3 z :=
  guess_support y 3 p z

theorem norm_first (y : ℕ → ℝ) (p : ℝ) :
    ‖guessDual y 0 p‖ = 2 * |p-y 0| :=
  guess_norm y 0 p

theorem norm_later (y : ℕ → ℝ) (p : ℝ) :
    ‖guessDual y 3 p‖ = 2 * |p-y 3| :=
  guess_norm y 3 p

theorem maximal_first (y : ℕ → ℝ) {p : ℝ}
    (hp : p ∈ (Icc (0:ℝ) 1)) (hy : y 0 ∈ (Icc (0:ℝ) 1)) :
    ‖guessDual y 0 p‖ ≤ 2 :=
  guess_dual_bound y 0 hp hy

theorem maximal_later (y : ℕ → ℝ) {p : ℝ}
    (hp : p ∈ (Icc (0:ℝ) 1)) (hy : y 3 ∈ (Icc (0:ℝ) 1)) :
    ‖guessDual y 3 p‖ ≤ 2 :=
  guess_dual_bound y 3 hp hy

theorem curvature_first (y : ℕ → ℝ) :
    curvedLosses (Icc (0:ℝ) 1) (BanditRL.OnlineSubgradientPolicy.squareStream y) (fun _ => 2) 0 :=
  guess_losses y 0

theorem curvature_later (y : ℕ → ℝ) :
    curvedLosses (Icc (0:ℝ) 1) (BanditRL.OnlineSubgradientPolicy.squareStream y) (fun _ => 2) 4 :=
  guess_losses y 4

end Tests.OnlineGuessingDualCanary
