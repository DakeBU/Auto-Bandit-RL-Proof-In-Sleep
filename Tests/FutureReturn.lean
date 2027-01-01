import BanditRLProof.RL.FutureReturn
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.FutureReturnCanary

open BanditRLProof.PolicyGradient

def gain (x : Bool) : ℝ := if x then 1 else 0

theorem gain_range (x : Bool) : gain x ∈ Set.Icc 0 1 := by
  cases x <;> norm_num [gain]

theorem immediate (t : ℕ) (ω : ℕ → Bool) : futurePay gain 0 t ω = gain (ω t) := by
  rw [future_step gain 0 gain_range le_rfl zero_lt_one]
  ring

theorem flat (t : ℕ) (b : Bool) :
    futurePay gain (1/2) t (fun _ => b) = 2 * gain b := by
  have h := future_step gain (1/2) gain_range (by norm_num) (by norm_num) t (fun _ => b)
  change futurePay gain (1/2) t (fun _ => b) =
    gain b + 1/2 * futurePay gain (1/2) t (fun _ => b) at h
  linarith

def flipPath (n : ℕ) : Bool := decide (n % 2 = 0)

theorem alternating :
    pathReturn gain (1/2) flipPath = 4/3 := by
  have h := split_return gain (1/2) gain_range (by norm_num) (by norm_num) 2 flipPath
  have eq : futurePay gain (1/2) 2 flipPath = pathReturn gain (1/2) flipPath := by
    unfold futurePay
    apply congrArg (pathReturn gain (1/2))
    funext i
    simp [flipPath]
  rw [eq, Finset.sum_range_succ, Finset.sum_range_one] at h
  have h0 : gain (flipPath 0) = 1 := by norm_num [gain, flipPath]
  have h1 : gain (flipPath 1) = 0 := by norm_num [gain, flipPath]
  rw [h0, h1] at h
  linarith

theorem first_omitted :
    futurePay gain (1/2) 1 flipPath = 2/3 := by
  have h := split_return gain (1/2) gain_range (by norm_num) (by norm_num) 1 flipPath
  rw [alternating, Finset.sum_range_one, show gain (flipPath 0) = 1 by norm_num [gain, flipPath]] at h
  linarith

theorem sharp (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν] :
    Integrable (futurePay gain (1/2) 7) ν ∧
      futurePay gain (1/2) 7 (fun _ => true) = (1 - 1/2)⁻¹ := by
  refine ⟨(future_control _ _ (measurable_of_countable gain) gain_range
    (by norm_num) (by norm_num) ν 7).2.2, ?_⟩
  rw [flat]
  norm_num [gain]

end Tests.FutureReturnCanary
