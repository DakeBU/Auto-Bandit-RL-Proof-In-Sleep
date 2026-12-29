import BanditRLProof.OnlineOnePassExample
import Tests.OnlineEmpiricalLaw
import Tests.OnlineIndependentShuffle
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineOnePassExampleCanary

open BanditRL.OnlineSampling Tests.OnlineEmpiricalLawCanary Tests.OnlineIndependentShuffleCanary

def twoMean (y : ℕ → ℝ) : ℝ := (∑ t ∈ range 2, meanPredict y t) / 2
def twoRisk (u : ℝ) : ℝ := (u^2 + (u-1)^2)/2

theorem only_first (y : ℕ → ℝ) : twoMean y = (1/2 + y 0)/2 := by
  norm_num [twoMean, sum_range_succ, meanPredict, empiricalMean]

theorem order_starts_zero : twoMean (binaryOrder (Equiv.refl _)) = 1/4 := by
  rw [only_first]
  norm_num [binaryOrder]

theorem order_starts_one : twoMean (binaryOrder flipBit) = 3/4 := by
  rw [only_first]
  norm_num [binaryOrder, flipBit]

theorem two_regret (σ : Equiv.Perm bit) :
    (∑ t ∈ range 2, (meanPredict (binaryOrder σ) t - binaryOrder σ t)^2) -
      (∑ t ∈ range 2, (1/2 - binaryOrder σ t)^2) = 3/4 := by
  have h := choose_both_orders.surjective σ
  obtain ⟨i,rfl⟩ := h
  fin_cases i <;> norm_num [permuteBit, flipBit, binaryOrder, meanPredict,
    empiricalMean, sum_range_succ, Equiv.swap_apply_def]

theorem shuffled_excess (σ : Equiv.Perm bit) :
    twoRisk (twoMean (binaryOrder σ)) = twoRisk (1/2) + 1/16 := by
  have h := (empirical_gap σ).2.2.1
  change (∑ t ∈ range 2, (twoMean (binaryOrder σ) - binaryOrder σ t)^2) / 2 =
    (∑ t ∈ range 2, (1/2 - binaryOrder σ t)^2) / 2 + 1/16 at h
  have e (u : ℝ) : (∑ t ∈ range 2, (u - binaryOrder σ t)^2) / 2 = twoRisk u := by
    have k := fixed_order id (fun i => (u - bitReal i)^2) σ
    norm_num [bit, Fin.sum_univ_two, bitReal] at k
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change ((u - bitReal (σ 0))^2 + (u - bitReal (σ 1))^2) / 2 = twoRisk u
    unfold bitReal twoRisk
    rw [k]
  rwa [e,e] at h

theorem replacement_excess (y : ℕ → ℝ) (hy : y 0 = 0 ∨ y 0 = 1) :
    twoRisk (twoMean y) = twoRisk (1/2) + 1/16 := by
  rw [only_first]
  rcases hy with h | h <;> norm_num [h, twoRisk]

end Tests.OnlineOnePassExampleCanary
