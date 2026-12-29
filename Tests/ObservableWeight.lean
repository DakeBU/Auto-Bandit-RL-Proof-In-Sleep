import BanditRLProof.RL.ObservableWeight
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.ObservableWeightCanary

open BanditRLProof.PolicyGradient

def signWeight (x : Bool × Bool) : ℝ × ℝ :=
  if x.2 then (1, -1) else (-1, 1)

def win (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

theorem weight_cap (x : Bool × Bool) : ‖signWeight x‖ ≤ 1 := by
  unfold signWeight
  split <;> norm_num [Prod.norm_def]

theorem win_range (x : Bool × Bool) : win x ∈ Set.Icc 0 1 := by
  unfold win
  split <;> simp

theorem known_multiplier {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Y Z : Ω → ℝ)
    (hi : Integrable Y ν) (he : ν[Y | ⊥] =ᵐ[ν] Z) :
    (∫ ω, Y ω * (-3) ∂ν) = ∫ ω, Z ω * (-3) ∂ν :=
  (observed_weight ν ⊥ bot_le Y Z (fun _ => (-3:ℝ)) hi stronglyMeasurable_const
    (hi.mul_const _) he).2

theorem revealed_bit :
    let y := fun b : Bool => if b then (1:ℝ) else 0
    let s := fun b : Bool => if b then (1:ℝ) else -1
    ((∑ b, y b) / 2 = 1 / 2) ∧ ((∑ b, y b * s b) / 2 = 1 / 2) ∧
      (∑ b, (1 / 2) * s b) / 2 = 0 := by
  norm_num [Fintype.sum_bool]

theorem paired_mean (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (π : Kernel Bool Bool) [IsMarkovKernel π] (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    (∫ ω, futurePay win (1/2) t ω • signWeight (ω t) ∂ν) =
      ∫ ω, actionValue P π win (1/2) (ω t) • signWeight (ω t) ∂ν :=
  (weighted_return P π μ win (1/2) win_range (by norm_num) (by norm_num)
    signWeight 1 weight_cap t).2.2

theorem alternating (ω : ℕ → Bool × Bool)
    (h0 : win (ω 0) = 1) (h1 : win (ω 1) = 0) (hp : ∀ i, ω (2+i) = ω i) :
    futurePay win (1/2) 0 ω = 4/3 := by
  have h := future_step win (1/2) win_range (by norm_num) (by norm_num) 0 ω
  have k := future_step win (1/2) win_range (by norm_num) (by norm_num) 1 ω
  have e : futurePay win (1/2) 2 ω = futurePay win (1/2) 0 ω := by
    simp only [futurePay, hp, zero_add]
  rw [h0] at h
  rw [h1] at k
  norm_num at h k
  linarith

end Tests.ObservableWeightCanary
