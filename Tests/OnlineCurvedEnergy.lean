import BanditRLProof.OnlineCurvedEnergy
import Tests.OnlineLossBoundary
import Tests.OnlineLossCharges
import Tests.OnlineCurvedCost
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedEnergyCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineLossBoundaryCanary Tests.OnlineLossChargesCanary Tests.OnlineCurvedCostCanary

abbrev constantSquare := squareStream (fun _ => 0)
abbrev squareSteps := curvedStep (fun _ => 2)
abbrev witnessR (u : ℝ) (T : ℕ) :=
  regret unitInterval squareSteps constantSquare 1 observedSlope u T

theorem square_all_nonneg (t : ℕ) (x : ℝ) : 0 ≤ constantSquare t x :=
  EReal.coe_nonneg.mpr (sq_nonneg _)

theorem square_is_self (t : ℕ) :
    SelfBoundedOn (fun z => ‖z‖) (constantSquare t) unitInterval.carrier 2 := by
  rw [self_euclidean]
  have h := square_available (fun _ => 0) t
  refine ⟨h.1,⟨0,fun x => by simpa using square_all_nonneg t x⟩,h.2,?_⟩
  intro x _ g hg
  have hz : (⨅ y, constantSquare t y) = 0 := by
    refine le_antisymm ((iInf_le _ 0).trans ?_) (le_iInf (square_all_nonneg t))
    simp [constantSquare,squareStream]
  have he (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' _ _
  have hs := hg (g/2)
  simp only [constantSquare,squareStream,sub_zero,he,← EReal.coe_add,EReal.coe_le_coe_iff] at hs
  rw [hz]
  simp only [constantSquare,squareStream,sub_zero,EReal.toReal_coe,EReal.toReal_zero,
    Real.norm_eq_abs,sq_abs]
  have eg : g = 2*x := by nlinarith [sq_nonneg (g-2*x)]
  rw [eg]
  exact le_of_eq (by ring)

theorem one_feasible : (1:ℝ) ∈ unitInterval.carrier :=
  show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩

theorem zero_feasible : (0:ℝ) ∈ unitInterval.carrier :=
  show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩

theorem shifted_feedback (t T : ℕ) (ht : t < T) :
    let x := output unitInterval squareSteps constantSquare 1 observedSlope t
    let g := selected unitInterval squareSteps constantSquare 1 observedSlope t
    0 ≤ (constantSquare t x).toReal - (-1) ∧
    ‖g‖^2 ≤ 2*2*((constantSquare t x).toReal - (-1)) := by
  refine curved_shifted_energy unitInterval 2 2 (by norm_num) (by norm_num)
    constantSquare 1 observedSlope T one_feasible (fun i _ => square_is_self i)
    (square_feedback _ _ _ _) (fun _ => -1) ?_ t ht
  exact fun i _ x => le_trans (by norm_num : ((-1:ℝ) : EReal) ≤ 0) (square_all_nonneg i x)

theorem shifted_cost : costAbove constantSquare (fun _ => -1) 0 3 = 3 := by
  norm_num [costAbove,constantSquare,squareStream]

theorem support_cap (t : ℕ) :
    ‖selected unitInterval squareSteps constantSquare 1 observedSlope t‖ ≤ 2 := by
  have he : squareSteps = guessSchedule := by
    funext i
    rw [squareSteps,constant_step,guessSchedule,one_div,mul_comm]
  rw [he]
  exact square_norm _ _ one_feasible t zero_feasible

theorem shifted_guarantee :
    witnessR 0 3 ≤ curvedLogBound 2 2 2 3 := by
  have h := curved_small_loss unitInterval 2 2 (by norm_num) (by norm_num)
    constantSquare 1 observedSlope 3 one_feasible (fun t _ => square_is_self t)
    (fun t _ => square_modulus _ t) (square_feedback _ _ _ _) (fun _ => -1)
    (fun t _ x => le_trans (by norm_num : ((-1:ℝ) : EReal) ≤ 0) (square_all_nonneg t x))
    2 (fun t _ => support_cap t) 0 zero_feasible
  rwa [shifted_cost] at h

end Tests.OnlineCurvedEnergyCanary
