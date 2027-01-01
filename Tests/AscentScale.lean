import BanditRLProof.RL.AscentScale
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentScaleCanary

open BanditRLProof.PolicyGradient

abbrev absorb : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic (fun x => x.1) (measurable_of_countable _)

def mark (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

theorem mark_range (x : Bool × Bool) : mark x ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split <;> simp

theorem endpoint_hit (π : Kernel Bool Bool) [IsMarkovKernel π] :
    visits (planMass absorb 0 (Measure.dirac false) π) false = 1 := by
  simpa [measureReal_def] using
    (average_flow absorb π le_rfl zero_lt_one (Measure.dirac false)).1.2 false

theorem endpoint_miss (π : Kernel Bool Bool) [IsMarkovKernel π] :
    visits (planMass absorb 0 (Measure.dirac false) π) true = 0 := by
  simpa [measureReal_def] using
    (average_flow absorb π le_rfl zero_lt_one (Measure.dirac false)).1.2 true

def fromLow := gradientTrajectory (logitReturn absorb (Measure.dirac false) 0 mark) (1/8) 0

theorem untouched (t : ℕ) (a : Bool) : fromLow t true a = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    letI := softmax_table_markov (fromLow t)
    have h := gradient_trajectory_entry absorb (Measure.dirac false) 0 le_rfl zero_lt_one
      mark mark_range (1/8) 0 t true a
    change fromLow (t+1) true a = fromLow t true a + _ at h
    rw [h,endpoint_miss,ih]
    ring

theorem reached_scale (π : Kernel Bool Bool) [IsMarkovKernel π] :
    (1/8:ℝ) * (1-0)⁻¹ * visits (planMass absorb 0 (Measure.dirac false) π) false = 1/8 := by
  norm_num [endpoint_hit]

end Tests.AscentScaleCanary
