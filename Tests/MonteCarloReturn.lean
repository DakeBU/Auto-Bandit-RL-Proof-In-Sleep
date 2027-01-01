import BanditRLProof.RL.MonteCarloReturn
import Tests.ObservableWeight
import Tests.OuterRemainder
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.MonteCarloReturnCanary

open BanditRLProof.PolicyGradient Tests.ObservableWeightCanary Tests.OuterRemainderCanary

theorem paired_series (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    (∫ ω, ∑' t, ((1:ℝ)/2)^t • (futurePay win (1/2) t ω • signWeight (ω t)) ∂ν) =
      ∫ ω, ∑' t, ((1:ℝ)/2)^t • (actionValue P π win (1/2) (ω t) • signWeight (ω t)) ∂ν :=
  (monte_carlo_mean P π μ win (1/2) win_range (by norm_num) (by norm_num)
    signWeight 1 zero_le_one weight_cap).2.2.1

theorem third_cut (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    ‖(∫ ω, ∑' t, ((1:ℝ)/2)^t • (actionValue P π win (1/2) (ω t) • signWeight (ω t)) ∂ν) -
      ∫ ω, ∑ t ∈ range 3, ((1:ℝ)/2)^t • (futurePay win (1/2) t ω • signWeight (ω t)) ∂ν‖ ≤
        1 / 2 := by
  have h := (monte_carlo_mean P π μ win (1/2) win_range (by norm_num) (by norm_num)
    signWeight 1 zero_le_one weight_cap).2.2.2 3
  convert h using 1
  norm_num

theorem arbitrary_table (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (w : Bool × Bool → ℝ × ℝ) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    Tendsto (fun T : ℕ => ∫ ω, ∑ t ∈ range T,
      ((1:ℝ)/2)^t • (futurePay win (1/2) t ω • w (ω t)) ∂ν) atTop
      (𝓝 (∫ ω, ∑' t, ((1:ℝ)/2)^t • (actionValue P π win (1/2) (ω t) • w (ω t)) ∂ν)) :=
  (finite_weight_mean P π μ win (1/2) win_range (by norm_num) (by norm_num) w).2.2.2

theorem trajectory_cut_is_different :
    let γ : ℝ := 1 / 2
    let full := (1 - γ)⁻¹ ^ 2
    let shorter := ∑ t ∈ range 3, γ ^ t * ∑ j ∈ range (3-t), γ ^ j
    full - shorter > γ^3 * 1 / (1-γ)^2 := by
  norm_num [sum_range_succ]

def localScore (x : Bool × Bool) : ℝ :=
  deriv (fun z : ℝ => Real.log ((1 + z * (if x.2 then 1 else -1)) / 2)) 0

theorem log_slope (x : Bool × Bool) :
    localScore x = if x.2 then 1 else -1 := by
  let a : ℝ := if x.2 then 1 else -1
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1).div_const 2
  have hl := (h.log (by norm_num)).deriv
  unfold localScore
  change deriv (fun z : ℝ => Real.log ((1 + z * a) / 2)) 0 = a
  rw [hl]
  ring

theorem local_mean (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    (∫ ω, ∑' t, ((1:ℝ)/2)^t • (futurePay win (1/2) t ω * localScore (ω t)) ∂ν) =
      ∫ ω, ∑' t, ((1:ℝ)/2)^t • (actionValue P π win (1/2) (ω t) * localScore (ω t)) ∂ν :=
  (finite_weight_mean P π μ win (1/2) win_range (by norm_num) (by norm_num) localScore).2.2.1

end Tests.MonteCarloReturnCanary
