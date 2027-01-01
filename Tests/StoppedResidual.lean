import BanditRLProof.RL.StoppedResidual
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.StoppedResidualCanary

open BanditRLProof.RL.FixedPrior

theorem double_edge : stoppedAdd 0 0 1 = 0 ∧ lossCeiling 0 1 0 = 2 := by
  norm_num [stoppedAdd,lossCeiling]

theorem exact_success : lossCeiling 1 (1/3) 1 = 0 :=
  frozen_right 1 _ 1 (by norm_num) le_rfl

theorem exact_mistake : lossCeiling 1 (1/3) (-1) = 2/3 := by
  norm_num [lossCeiling]

theorem hit_identity (x b : ℝ) : Real.exp (-x*b)*Real.exp (-x*(-b)) = 1 := by
  rw [← Real.exp_add]
  ring_nf
  simp

theorem internal_charge : testResidual 1 (1/3) (1/2) (-1) = -4/3 := by
  norm_num [testResidual]

theorem frozen_charge : testResidual 1 (1/3) (-1) 1 = 0 := by
  norm_num [testResidual]

theorem spent_test (x z : ℝ) :
    2*(stoppedAdd 1 0 z - 0) - 2*testResidual 1 x 0 z = 2*x := by
  norm_num [stoppedAdd,testResidual]
  ring

theorem unweighted_only :
    ((1:ℝ)+(-1))/2 = 0 ∧ (1*1+2*(-1:ℝ))/2 ≠ 0 := by norm_num

end Tests.StoppedResidualCanary
