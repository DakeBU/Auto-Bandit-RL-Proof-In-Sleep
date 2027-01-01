import BanditRLProof.RL.AscentRow
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentRowCanary

open BanditRLProof.PolicyGradient

def signTest (a : Bool) : ℝ := if a then 1 else -1

theorem even_pair (a : Bool) : softmaxProbability (0 : Bool → ℝ) a = 1 / 2 := by
  norm_num [softmaxProbability, softmaxDenominator, Fintype.sum_bool]

theorem balanced_pair : ∑ a, softmaxProbability (0 : Bool → ℝ) a * signTest a = 0 := by
  norm_num [Fintype.sum_bool, even_pair, signTest]

theorem negative_mass : ∑ a, ascentRow 0 signTest (-3) a = 0 := by
  rw [ascent_row_mass _ _ _ balanced_pair]
  simp

theorem large_step : 0 ≤ ∑ a, softmaxProbability (ascentRow 0 signTest 100) a * signTest a :=
  ascent_row_gain _ _ _ (by norm_num) balanced_pair

theorem strict_gain (c : ℝ) (h : 0 < c) :
    0 < ∑ a, softmaxProbability (ascentRow 0 signTest c) a * signTest a := by
  rw [Fintype.sum_bool]
  have hd := softmaxDenominator_pos (ascentRow 0 signTest c)
  simp only [signTest, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, ← sub_eq_add_neg]
  apply sub_pos.mpr
  apply (div_lt_div_iff_of_pos_right hd).mpr
  rw [Real.exp_lt_exp]
  norm_num [ascentRow,even_pair,signTest]
  linarith

theorem uncentered : (∑ a : Unit, ascentRow 0 (fun _ => 1) 1 a) ≠ 0 := by
  norm_num [ascentRow, softmaxProbability, softmaxDenominator]

end Tests.AscentRowCanary
