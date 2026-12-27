import BanditRLProof.RL.BarrierObjective
import Tests.UniformRowKL
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierObjectiveCanary

open BanditRLProof.PolicyGradient Tests.UniformRowKLCanary

def rows (s : Bool) (a : Bool) : ℝ := if s then tilt a else 0
def linearPay (x : Bool → Bool → ℝ) := 2 * x true true

theorem average_check :
    barrierObjective linearPay 3 rows = linearPay rows - 3 * (1/2 * uniformRowKL tilt) := by
  rw [barrier_average]
  have he : rows false = 0 := by ext; simp [rows]
  have hu : rows true = tilt := by ext; simp [rows]
  simp [he,hu,uniform_row_zero]

theorem omit_penalty :
    barrierObjective linearPay 0 rows = linearPay rows := by simp [barrierObjective]

theorem origin : barrierObjective linearPay 3 0 = 0 :=
  (barrier_bounds linearPay 3 (by norm_num) rows).2.trans (by simp [linearPay])

theorem upper : barrierObjective linearPay 3 rows ≤ linearPay rows :=
  (barrier_bounds linearPay 3 (by norm_num) rows).1

theorem signed_origin : barrierObjective linearPay (-3) 0 = linearPay 0 := by
  rw [barrier_average]
  simp [uniform_row_zero]

end Tests.BarrierObjectiveCanary
