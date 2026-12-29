import BanditRLProof.RL.PolicyIncrement
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.PolicyIncrementCanary

open BanditRLProof.PolicyGradient

def track : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.snd measurable_snd

instance track_markov : IsMarkovKernel track := by unfold track; infer_instance

def lock (a : Bool) : Kernel Bool Bool := Kernel.const _ (Measure.dirac a)

instance lock_markov (a) : IsMarkovKernel (lock a) := by unfold lock; infer_instance

def previous (x : Bool × Bool) : ℝ := if x.1 then 1 else 0

theorem previous_range (x : Bool × Bool) : previous x ∈ Set.Icc 0 1 := by
  unfold previous
  split <;> simp

theorem new_mass :
    visits (planMass track (1/2) (Measure.dirac false) (lock true)) true = 1/2 := by
  obtain ⟨flow,total,_⟩ := average_flow track (lock true) (γ := 1/2)
    (by norm_num) (by norm_num) (Measure.dirac false)
  let d := planMass track (1/2) (Measure.dirac false) (lock true)
  have h : incoming track d true = 1 := by
    refine Eq.trans (b := ∑ x, d x) (sum_congr rfl ?_) total
    rintro ⟨s,a⟩ _
    cases a
    · rw [show d (s,false) = 0 by
        unfold d
        rw [discounted_factor track (lock true) _ _ (by norm_num) (by norm_num)]
        simp [lock, Measure.real], mul_zero]
    · simp [track, Kernel.deterministic_apply, Measure.real]
  rw [flow.2 true, h]
  norm_num [Measure.real]

theorem old_mass :
    visits (planMass track (1/2) (Measure.dirac false) (lock false)) true = 0 := by
  obtain ⟨flow,_,_⟩ := average_flow track (lock false) (γ := 1/2)
    (by norm_num) (by norm_num) (Measure.dirac false)
  let d := planMass track (1/2) (Measure.dirac false) (lock false)
  have h : incoming track d true = 0 := by
    apply sum_eq_zero
    rintro ⟨s,a⟩ _
    cases a
    · simp [track, Kernel.deterministic_apply, Measure.real]
    · rw [show d (s,true) = 0 by
        unfold d
        rw [discounted_factor track (lock false) _ _ (by norm_num) (by norm_num)]
        simp [lock, Measure.real], mul_zero]
  rw [flow.2 true, h]
  simp [Measure.real]

theorem new_value :
    primalCost (Measure.dirac false) (stateValue track (lock true) previous (1/2)) = 1 := by
  rw [(average_flow track (lock true) (by norm_num) (by norm_num)
    (Measure.dirac false)).2.2 _ previous_range, Fintype.sum_prod_type]
  have h := new_mass
  simp [previous, visits] at h ⊢
  rw [h]
  norm_num

theorem unchanged_policy (s : Bool) :
    ∑ a, (lock true s).real {a} * advantage track previous (1/2) (lock true) (s,a) = 0 := by
  rw [row_difference track (lock true) (1/2) (by norm_num) (by norm_num) previous
    previous_range (lock true)]
  simp

end Tests.PolicyIncrementCanary
