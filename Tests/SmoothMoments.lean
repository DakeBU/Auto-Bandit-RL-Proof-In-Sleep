import BanditRLProof.RL.SmoothMoments
import BanditRLProof.RL.EmpiricalDeviation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace Tests.SmoothMomentsCanary

open BanditRLProof.PolicyGradient

open BanditRLProof.DiscountedRL

def bowl (x : ℝ) := -(x^2)

def start (_ : Bool) : ℝ := -1/2

def toss (b : Bool) : ℝ := if b then 2 else 0

def nextPoint (b : Bool) := start b + (1/2:ℝ) * toss b

theorem bowl_smooth : gradientSmooth bowl 2 :=
  (smooth_equiv (by norm_num : (0:ℝ) ≤ 2)).mpr negative_square.1

theorem bowl_gradient (x : ℝ) : gradient bowl x = -(2*x) := by
  have h : HasDerivAt bowl (-(2*x)) x := by
    simpa [bowl] using (hasDerivAt_pow 2 x).neg
  exact h.hasGradientAt'.gradient

theorem start_second : MemLp start 2 fairBit := memLp_const _

theorem initial_gradient (b : Bool) : gradient bowl (start b) = 1 := by
  norm_num [bowl_gradient,start]

theorem initial_moment : MemLp (fun b => gradient bowl (start b)) 2 fairBit :=
  (gradient_second fairBit (by norm_num) bowl_smooth start measurable_const start_second).2

theorem initial_value : Integrable (fun b => bowl (start b)) fairBit :=
  smooth_integrable fairBit (by norm_num) bowl_smooth start measurable_const start_second

end Tests.SmoothMomentsCanary
