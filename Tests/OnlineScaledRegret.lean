import BanditRLProof.OnlineScaledRegret
import Tests.OnlineScaledFee
import Tests.OnlineScaledComparison
import Tests.OnlineScaledMinimum

namespace Tests.OnlineScaledRegretCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy
open Tests.OnlineScaledFeeCanary
open Tests.OnlineScaledComparisonCanary
open Tests.OnlineScaledMinimumCanary

local notation "PriceScale" => (![1,49/24] : Fin 2 → ℝ)
local notation "SplitMass" => (![1/2,1/2] : Fin 2 → ℝ)
local notation "Favorable" => (![-1,-7/8] : Fin 2 → ℝ)
local notation "EdgePoint" => (![1,0] : Fin 2 → ℝ)

theorem signed_fees : ∀ i, |Favorable i| ≤ PriceScale i := by
  intro i
  fin_cases i <;> norm_num

theorem constant_play (T : ℕ) :
    scalePlay (1/5) PriceScale (fun _ => Favorable) (fun _ => SplitMass) T :=
  ⟨by norm_num,two_scale_pos,center_valid,center_pos,fun _ _ => ⟨signed_fees,no_motion⟩⟩

theorem arbitrary_path (g : ℕ → Fin 2 → ℝ) (T : ℕ)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ PriceScale i) :
    ∃ x, x 0 = SplitMass ∧ scalePlay (1/5) PriceScale g x T :=
  scale_run_exists g T (by norm_num) two_scale_pos center_valid center_pos hg

theorem single_round_cost (u : Fin 2 → ℝ) (hu : u ∈ nonnegativeMassSimplex 2 1) :
    1/5 * (∑ i, Favorable i * (SplitMass i - u i)) ≤
      (1/5)^2 * (∑ i, u i * Favorable i ^ 2 / PriceScale i) := by
  have h := (scale_round (by norm_num) le_rfl two_scale_pos center_valid center_pos
    signed_fees no_motion u hu).2
  simpa only [sub_self,zero_add] using h

theorem all_rounds_cost (T : ℕ) :
    (T:ℝ) / 16 ≤ (Real.log 2 + 25/48) / (1/5) + 1/5 * T := by
  have h := scale_play_regret (constant_play T) le_rfl _ edge_valid
  rw [edge_formula] at h
  norm_num [Fin.sum_univ_two] at h
  linarith only [h]

theorem empty_play (g : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → ℝ)
    (h : scalePlay (1/5) PriceScale g x 0) :
    0 ≤ divergence (weightedEntropy PriceScale) EdgePoint (x 0) / (1/5) := by
  simpa only [range_zero,sum_empty,mul_zero,add_zero] using
    scale_play_regret h le_rfl _ edge_valid

theorem edge_start_excluded (g x : ℕ → Fin 2 → ℝ) (h : x 0 = EdgePoint) :
    ¬ scalePlay (1/5) PriceScale g x 0 := by
  intro play
  have hp := play.2.2.2.1 1
  rw [h] at hp
  norm_num at hp

end Tests.OnlineScaledRegretCanary
