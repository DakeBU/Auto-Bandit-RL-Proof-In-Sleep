import BanditRLProof.RL.AscentReciprocal
import Tests.AscentRow
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentReciprocalCanary

open BanditRLProof.PolicyGradient Tests.AscentRowCanary

theorem equality_at_rest (x : ℝ) :
    Real.exp (-(x+0)) * 0 = Real.exp (-x) - Real.exp (-(x+0)) := by simp

theorem scalar_down (x : ℝ) :
    Real.exp (-(x-2)) * (-2) ≤ Real.exp (-x) - Real.exp (-(x-2)) := by
  simpa only [sub_eq_add_neg] using reciprocal_exp_step x (-2)

theorem uniform_bound (a : Bool) :
    |2 * (softmaxProbability (0 : Bool → ℝ) a * (-3))| ≤ 2 * 3 :=
  row_step_range 0 (fun _ => -3) 2 2 3 (by constructor <;> norm_num) (by norm_num)
    (by intro; norm_num) a

theorem rise_test (a : Bool) :
    Real.exp (-ascentRow 0 (fun _ => -3) 2 a) - Real.exp (-((0 : Bool → ℝ) a)) ≤
      Real.exp (2*3) * (2*3) / softmaxDenominator (0 : Bool → ℝ) :=
  row_reciprocal_growth 0 (fun _ => -3) 2 2 3 (by constructor <;> norm_num) (by norm_num)
    (by intro; norm_num) a

theorem strict_drop (z : Bool → ℝ) (i : Bool) :
    Real.exp (-ascentRow z (fun _ => 2) 3 i) < Real.exp (-z i) := by
  have hd := softmaxDenominator_pos z
  have h := row_reciprocal_drop z (fun _ => 2) 3 1 4 2 1 (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by intro; norm_num) i (by norm_num)
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) h)

end Tests.AscentReciprocalCanary
