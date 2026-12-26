import BanditRLProof.OnlineIndexWeight

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12, pp. 24 and 37–38.
A linear weight gives a charge G²/μ times the ratio of the current to the next round number. The sum divided by total weight is bounded by 2G²/(μ(T+1)).
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem index_charge (μ G : ℝ) (hm : 0 < μ) (t : ℕ) :
    (indexWeight t * G)^2 / (∑ i ∈ range (t+1), indexWeight i * μ) / 2 =
      (G^2 / μ) * (((t:ℝ)+1) / ((t:ℝ)+2)) := by
  rw [← Finset.sum_mul,index_mass,Nat.cast_succ,indexWeight]
  have hp : 0 < (t:ℝ)+1 := by positivity
  have hq : 0 < (t:ℝ)+1+1 := by positivity
  have hz : 0 < (t:ℝ)+2 := by positivity
  field_simp
  ring

theorem index_budget (μ G : ℝ) (hm : 0 < μ) (T : ℕ) (ht : 0 < T) :
    ((∑ t ∈ range T, (indexWeight t * G)^2 / (∑ i ∈ range (t+1), indexWeight i * μ)) / 2) /
      (∑ t ∈ range T, indexWeight t) ≤ 2 * G^2 / (μ * ((T:ℝ)+1)) := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast ht
  have h : (∑ t ∈ range T, (indexWeight t * G)^2 /
      (∑ i ∈ range (t+1), indexWeight i * μ)) / 2 ≤ (T:ℝ) * (G^2/μ) := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ _t ∈ range T, G^2/μ := by
        apply sum_le_sum
        intro t _
        rw [index_charge μ G hm]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      _ = _ := by simp
  rw [index_mass]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  exact le_of_eq (by field_simp)

end BanditRL.OnlineTraining
