import BanditRLProof.RL.VanishingIncrement
import Tests.PolicyIncrement
import Tests.OccupationContinuity
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.VanishingIncrementCanary

open BanditRLProof.PolicyGradient Tests.PolicyIncrementCanary Tests.OccupationContinuityCanary

theorem cusp_product :
    HasFDerivAt (fun t : ℝ => |t| * t) (0 : ℝ →L[ℝ] ℝ) 0 := by
  have h := vanishing_product (fun t : ℝ => |t|) id 0 _
    (continuousAt_id.abs) (hasFDerivAt_id _) rfl
  simpa using h

def slope (x : Bool × Bool) : ℝ := if x.2 then 1/2 else -(1/2)

def move (x : Bool × Bool) : ℝ →L[ℝ] ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (slope x)

theorem wave_motion (x : Bool × Bool) :
    HasFDerivAt (fun z => (wave z x.1).real {x.2}) (move x) 0 := by
  have h : HasDerivAt p (1/2) 0 := by
    have hi := hasDerivAt_id' (0:ℝ)
    have hd := (hi.pow 2).const_add 1
    simpa [p] using ((hi.div hd (by norm_num)).const_add 1).div_const 2
  have a : HasDerivAt (fun z => (wave z x.1).real {x.2}) (slope x) 0 := by
    simp_rw [wave_entry]
    unfold slope
    split
    · exact h
    · exact h.const_sub 1
  exact a.hasFDerivAt

theorem positive_slope (s : Bool) : move (s,true) 1 = 1/2 := by
  simp [move, slope]

theorem zero_sum (s : Bool) :
    move (s,true) 1 + move (s,false) 1 = 0 := by
  simp [move, slope]

end Tests.VanishingIncrementCanary
