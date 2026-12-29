import BanditRLProof.RL.AscentLimit
import Tests.AscentRow
import Tests.AscentReciprocal
import Tests.AscentDenominator
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentLimitCanary

open BanditRLProof.PolicyGradient Tests.AscentRowCanary Tests.AscentReciprocalCanary Tests.AscentDenominatorCanary

theorem flat_update (z : Unit → ℝ) : z = ascentRow z 0 3 := by
  funext a
  simp [ascentRow]

theorem flat_tail (N : ℕ) (z : Unit → ℝ) :
    ∃ t ≥ N, (fun _ : ℕ => (0:ℝ)) t < 1 := by
  exact no_persistent_gain (fun _ => z) (fun _ => 0) (fun _ => 3) 1 3 0
    (by norm_num) (by norm_num) (by intro; constructor <;> norm_num)
    (by intros; simp) (by intro; simp) (fun _ => flat_update z) () 1 (by norm_num) N

theorem flat_limit (z : Unit → ℝ) (v : ℝ) (hv : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 v)) :
    v ≤ 0 := by
  exact row_limit_nonpos (fun _ => z) (fun _ => 0) (fun _ => 3) 1 3 0
    (by norm_num) (by norm_num) (by intro; constructor <;> norm_num)
    (by intros; simp) (by intro; simp) (fun _ => flat_update z) () v hv

theorem zero_failure :
    let b := fun a : Bool => if a then (1:ℝ) else -1
    (∑ a, softmaxProbability 0 a * b a = 0) ∧ ascentRow 0 b 0 = 0 ∧ 0 < b true := by
  intro b
  refine ⟨?_,?_,by simp [b]⟩
  · norm_num [b, softmaxProbability, softmaxDenominator, Fintype.sum_bool]
  · funext a
    simp [ascentRow]

theorem lower_floor (l : ℝ) (hl : 0 < l) (u : ℝ) :
    (0:ℝ) ∉ Set.Icc l u := fun h => hl.not_ge h.1

end Tests.AscentLimitCanary
