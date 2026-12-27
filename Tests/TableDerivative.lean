import BanditRLProof.RL.TableDerivative
import Tests.TableVector
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TableDerivativeCanary

open BanditRLProof.PolicyGradient Tests.TableVectorCanary

def bowl (θ : Unit → Unit → ℝ) : ℝ := -(θ () () ^ 2)
def start (_ _ : Unit) : ℝ := 1

theorem bowl_table (θ : Unit → Unit → ℝ) :
    tableGradient bowl θ = (-2:ℝ) • θ := by
  ext s a
  cases s
  cases a
  have hh := (((hasDerivAt_id' (0 : ℝ)).const_add (θ () ())).pow 2).neg
  simpa [tableGradient, bowl, logitUnit] using hh.deriv

theorem bowl_diff : Differentiable ℝ (tableObjective bowl) := by
  let f : EuclideanSpace ℝ (Unit × Unit) →L[ℝ] ℝ := EuclideanSpace.proj ((),())
  exact (f.differentiable.pow 2).neg

theorem bowl_vector (x : EuclideanSpace ℝ (Unit × Unit)) :
    gradient (tableObjective bowl) x = (-2:ℝ) • x := by
  let θ := fun s a : Unit => x (s,a)
  have hx : tableVector θ = x := by ext i; rfl
  rw [← hx, gradient_table_vector _ _ (bowl_diff _), bowl_table]
  rfl

theorem first_update :
    gradientTrajectory bowl (1/2) start 1 = 0 := by
  rw [gradientTrajectory, gradientTrajectory, bowl_table]
  ext
  norm_num [start]

theorem flat_trajectory (t : ℕ) : gradientTrajectory bowl 0 start t = start := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gradientTrajectory, ih, zero_smul, add_zero]

end Tests.TableDerivativeCanary
