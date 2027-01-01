import BanditRLProof.RL.StateMismatch
import Tests.BarrierStationarity
import Tests.BarrierCoverage
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.StateMismatchCanary

open BanditRLProof.PolicyGradient Tests.BarrierStationarityCanary Tests.BarrierCoverageCanary

def half (_ : Bool) : ℝ := 1/2
def point (s : Bool) : ℝ := if s then 1 else 0

theorem two_state_upper : stateMismatch half point ≤ 2 := by
  apply (finite_mismatch _ _ (fun _ => by norm_num [half])
    (fun s => by cases s <;> norm_num [point]) (fun s h => by norm_num [half] at h)
    2 (by norm_num)).mpr
  intro s
  cases s <;> norm_num [point,half]

theorem two_state_exact : stateMismatch half point = 2 := by
  refine le_antisymm two_state_upper ?_
  have h := Finset.le_sup' (fun s => |point s / half s|) (mem_univ true)
  exact le_trans (by norm_num [point,half]) h

theorem uncovered_quotient : stateMismatch (fun _ => 0) point = 0 := by
  simp [stateMismatch]

theorem missed_state : ¬ ∃ c : ℝ, ∀ s, point s ≤ c * 0 := by
  rintro ⟨c,h⟩
  have he := h true
  norm_num [point] at he

theorem signed_test : stateMismatch (fun _ : Unit => 1) (fun _ => -1) = 1 := by
  simp [stateMismatch]

theorem row_sum :
    (∑ x : Bool × Unit, point x.1 * 2) ≤ 2 * 1 *
      stateMismatch half (visits (fun x : Bool × Unit => point x.1)) := by
  apply weighted_advantage half (fun _ => by norm_num [half])
    (fun x : Bool × Unit => point x.1) (fun x => by change 0 ≤ point x.1; unfold point; split <;> norm_num)
    (fun s h => by norm_num [half] at h) (fun _ => 2) 1 (by norm_num)
  intro s a
  norm_num [half]

end Tests.StateMismatchCanary
