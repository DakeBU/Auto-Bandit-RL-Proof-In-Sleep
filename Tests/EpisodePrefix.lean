import BanditRLProof.RL.EpisodePrefix
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.EpisodePrefixCanary

open BanditRLProof.PolicyGradient

def onePay (_ : ℕ) : ℝ := 1

def oneVec (_ : ℕ) : ℝ := 1

def signVec (i : ℕ) : ℝ := if i = 0 then 1 else -1

theorem reward_ok (x) : onePay x ∈ Set.Icc (0 : ℝ) 1 := by simp [onePay]

theorem empty_vector (γ : ℝ) (w : ℕ → ℝ) (ω : ℕ → ℕ) :
    episodeVector onePay γ w 0 ω = 0 := by simp [episodeVector]

theorem no_observation (γ : ℝ) (t T : ℕ) (h : T ≤ t) (ω : ℕ → ℕ) :
    episodePay onePay γ T t ω = 0 := by
  simp [episodePay,Nat.sub_eq_zero_of_le h]

theorem two_retained :
    episodePay onePay (1/2) 2 0 id = 3/2 ∧ episodePay onePay (1/2) 2 1 id = 1 := by
  norm_num [episodePay,onePay,sum_range_succ]

theorem finite_two : episodeVector onePay (1/2) oneVec 2 id = 2 := by
  norm_num [episodeVector,episodePay,onePay,oneVec,sum_range_succ]

theorem past_only (χ : ℕ → ℕ) (h : χ 0 = 0) (g : χ 1 = 1) :
    episodeVector onePay (1/2) signVec 2 χ = episodeVector onePay (1/2) signVec 2 id := by
  apply episode_only_prefix
  intro i hi
  interval_cases i
  · exact h
  · exact g

theorem complete_future (t : ℕ) : futurePay onePay (1/2) t id = 2 := by
  simp only [futurePay,pathReturn,onePay,mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem same_sign (T : ℕ) :
    (∑ t ∈ range T, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t id • oneVec (id t))) -
      episodeVector onePay (1/2) oneVec T id =
      T * (((1:ℝ)/2)^T / (1-1/2)) := by
  rw [episode_difference onePay (1/2) reward_ok (by norm_num) (by norm_num),complete_future]
  simp [oneVec]
  ring

end Tests.EpisodePrefixCanary
