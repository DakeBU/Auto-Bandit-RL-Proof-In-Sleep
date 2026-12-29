import BanditRLProof.OnlineDoublingGuarantee
import Tests.OnlineDoublingBalls
import Tests.OnlineDoublingFeedback

namespace Tests.OnlineDoublingGuaranteeCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal
open Tests.OnlineDoublingBallsCanary
open Tests.OnlineDoublingFeedbackCanary

local notation "OneRate" => (fun i : Fin (gridDepth 1 + 1) =>
  gridRadius 1 (Fin.val i) / ((1:ℝ) * Real.sqrt (1:ℕ)))
local notation "SingleLine" => (fun (_ : ℕ) (x : ℝ) => (x : EReal))
local notation "FlatSeven" => (fun (_ : ℕ) (_ : ℝ) => ((7:ℝ) : EReal))

theorem flat_lipschitz (t : ℕ) : SourceLipschitzOn (FlatSeven t) Set.univ 0 := by
  refine ⟨fun _ _ => ⟨7,rfl⟩,?_⟩
  intro x _ y _
  simp

theorem flat_loss_gap (T : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    (∑ t ∈ range T, ((FlatSeven t (x t)).toReal - (FlatSeven t u).toReal)) = 0 :=
  doubling_zero FlatSeven (fun t _ => flat_lipschitz t) x u

theorem first_grid_log : (1:ℝ) = 1 + Real.log ((2:ℝ) ^ (gridDepth 1 + 1) - 1) := by
  norm_num [gridDepth, Real.logb]

theorem first_rate_allowed :
    0 < Real.sqrt 1 / (5 * Real.sqrt 1 + Real.sqrt (1:ℕ)) ∧
      Real.sqrt 1 / (5 * Real.sqrt 1 + Real.sqrt (1:ℕ)) ≤ 1/5 :=
  doubling_rate zero_lt_one first_grid_log

theorem first_rate_exact : Real.sqrt 1 / (5 * Real.sqrt 1 + Real.sqrt (1:ℕ)) = 1/6 := by
  norm_num

theorem first_comparator : ‖(-1:ℝ)‖ ≤ 1 * Real.sqrt (1:ℕ) := by norm_num

theorem unit_grid_rate_bound {p y : ℕ → Fin (gridDepth 1 + 1) → ℝ} {g : ℕ → ℝ}
    (h : doublingRun 1 zero_lt_one 1 OneRate (1/6) SingleLine p y g 1) :
    (∑ t ∈ range 1, ((SingleLine t (ensembleMix (p t) (y t))).toReal -
      (SingleLine t (-1)).toReal)) ≤ 2 * (16 + 2 * Real.sqrt 3) := by
  have h0 := theorem_6_37 zero_lt_one (R := 1) zero_lt_one (L := 1) zero_lt_one
    first_grid_log SingleLine (fun t _ => line_lipschitz t)
    (p := p) (y := y) (g := g) (by rw [first_rate_exact]; simpa using h) (-1) first_comparator
  refine h0.trans_eq ?_
  norm_num
  ring

theorem simultaneous_grid_test :
    ∃ (p y : ℕ → Fin (gridDepth 1 + 1) → ℝ) (g : ℕ → ℝ),
      doublingRun 1 zero_lt_one 1 OneRate (1/6) SingleLine p y g 1 ∧
      ∀ u : ℝ, ‖u‖ ≤ 1 →
        (∑ t ∈ range 1, ((SingleLine t (ensembleMix (p t) (y t))).toReal -
          (SingleLine t u).toReal)) ≤ max (2 * ‖u‖) 1 * (16 + 2 * Real.sqrt 3) := by
  obtain ⟨p,y,g,h,_,all⟩ := doubling_guarantee zero_lt_one (R := 1) zero_lt_one
    (L := 1) zero_lt_one first_grid_log SingleLine (fun t _ => line_lipschitz t)
    (fun t _ => line_support t)
  rw [first_rate_exact] at h
  refine ⟨p,y,g,by simpa using h,?_⟩
  intro u hu
  refine (all u (by simpa using hu)).trans_eq ?_
  norm_num
  ring_nf
  simp

end Tests.OnlineDoublingGuaranteeCanary
