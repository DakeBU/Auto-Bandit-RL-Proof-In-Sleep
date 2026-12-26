import BanditRLProof.RL.ScoreCentering
import Tests.SupportedScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.ScoreCenteringCanary

open BanditRLProof.PolicyGradient Tests.SupportedScoreCanary

def velocity (z : ℝ) (x : Unit × Bool) : ℝ :=
  (if x.2 then 1 else -1) * ((2*z)/(1+z^2)^2)

def differential (z : ℝ) (x : Unit × Bool) : ℝ →L[ℝ] ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (velocity z x)

theorem motion (z : ℝ) (x : Unit × Bool) :
    HasFDerivAt (fun u => (draw u x.1).real {x.2}) (differential z x) z := by
  have hd : HasDerivAt chance ((2*z)/(1+z^2)^2) z := by
    have h := (hasDerivAt_id' z).pow 2
    have hn : 1+z^2 ≠ 0 := by positivity
    unfold chance
    convert h.div (h.const_add 1) hn using 1
    norm_num
    ring
  have ht : HasDerivAt (fun u => (draw u x.1).real {x.2}) (velocity z x) z := by
    simp_rw [draw_mass]
    unfold velocity
    split
    · simpa using hd
    · simpa using hd.const_sub 1
  exact ht.hasFDerivAt

theorem inactive : differential 0 ((),true) = 0 := opening (differential 0 ((),true)) (motion 0 ((),true))

theorem row_mean (z : ℝ) :
    ∑ a, (draw z ()).real {a} • supportedScore draw z ((),a) = 0 :=
  supported_center draw z (differential z) (motion z) ()

theorem fair_mass (x : Unit × Bool) : (draw 1 x.1).real {x.2} = 1/2 := by
  rw [draw_mass]
  split <;> norm_num [chance]

theorem score_unit (x : Unit × Bool) :
    supportedScore draw 1 x 1 = if x.2 then 1 else -1 := by
  rw [(score_on_support draw 1 x _ (motion 1 x) (by rw [fair_mass]; norm_num)).2,
    fair_mass]
  unfold differential velocity
  split <;> norm_num [ContinuousLinearMap.smul_apply]

end Tests.ScoreCenteringCanary
