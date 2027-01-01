import BanditRLProof.RL.EpisodeRemainder
import Tests.EpisodePrefix
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.EpisodeRemainderCanary

open BanditRLProof.PolicyGradient Tests.EpisodePrefixCanary

theorem constant_inner :
    ‖(∑ t ∈ range 2, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t id • oneVec (id t))) -
      episodeVector onePay (1/2) oneVec 2 id‖ = (1:ℝ) := by
  rw [same_sign]
  norm_num

theorem opposite_inner :
    (∑ t ∈ range 2, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t id • signVec (id t))) -
      episodeVector onePay (1/2) signVec 2 id = 0 := by
  rw [episode_difference onePay (1/2) reward_ok (by norm_num) (by norm_num)]
  simp [sum_range_succ,signVec]

theorem full_four :
    (∑' t : ℕ, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t id • oneVec (id t))) = 4 := by
  simp only [complete_future,oneVec,smul_eq_mul,mul_one,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem both_tails :
    ‖(∑' t : ℕ, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t id • oneVec (id t))) -
      episodeVector onePay (1/2) oneVec 2 id‖ = (2:ℝ) := by
  rw [full_four,finite_two]
  norm_num

theorem uniform_two (w : ℕ → ℝ) (h : ∀ x, ‖w x‖ ≤ 1) (ω : ℕ → ℕ) :
    ‖(∑' t : ℕ, ((1:ℝ)/2)^t • (futurePay onePay (1/2) t ω • w (ω t))) -
      episodeVector onePay (1/2) w 2 ω‖ ≤ (2:ℝ) := by
  have b := episode_path_bound onePay (1/2) reward_ok (by norm_num) (by norm_num)
    w 1 (by norm_num) h 2 ω
  norm_num at b
  exact b

theorem first_only (w : ℕ → ℝ) (ω : ℕ → ℕ) :
    (∑' t : ℕ, (0:ℝ)^t • (futurePay onePay 0 t ω • w (ω t))) =
      episodeVector onePay 0 w 1 ω := by
  rw [tsum_eq_single 0]
  · simp [episodeVector,episodePay,onePay,futurePay,pathReturn,tsum_geometric_of_lt_one (le_refl (0:ℝ)) zero_lt_one]
  · intro i hi
    simp [zero_pow hi]

theorem half_decay :
    Tendsto (fun T : ℕ => ((1:ℝ)/2)^T / (1-1/2)^2 +
      T * (((1:ℝ)/2)^T / (1-1/2))) atTop (𝓝 0) := by
  simpa only [mul_one] using episode_decay (1/2) 1 (by norm_num) (by norm_num)

end Tests.EpisodeRemainderCanary
