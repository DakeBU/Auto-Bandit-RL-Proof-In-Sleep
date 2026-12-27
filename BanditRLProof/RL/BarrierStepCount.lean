import BanditRLProof.RL.UniformBarrierGap

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
Evaluate the cost of the prescribed gradient threshold. Bound its two contributions and combine them under the stated small-weight condition.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem barrier_stationarity_steps (γ κ n m β : ℝ) (hlt : γ < 1) (hk : 0 < κ)
    (hn : 0 < n) (hm : 0 < m) :
    2 * β * (1 / (1-γ)) / (κ / (2*n*m))^2 = 8 * β * n^2 * m^2 / ((1-γ) * κ^2) := by
  have hd := sub_pos.mpr hlt
  field_simp
  ring

theorem barrier_beta_cost (γ κ n m β : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (hk : 0 < κ)
    (hn : 1 ≤ n) (hm : 0 < m) (hb : β ≤ 8 * γ / (1-γ)^3 + 2 * κ / n) :
    8 * β * n^2 * m^2 / ((1-γ) * κ^2) ≤
      64 * n^2 * m^2 / ((1-γ)^4 * κ^2) + 16 * n * m^2 / ((1-γ) * κ) := by
  have hd := sub_pos.mpr hlt
  have hp : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hunit : γ ∈ Set.Icc 0 1 := ⟨hγ, hlt.le⟩
  have hr : β ≤ 8 / (1-γ)^3 + 2*κ/n :=
    hb.trans (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 8) hunit.2) (by positivity)) _)
  calc
    _ ≤ 8 * (8/(1-γ)^3 + 2*κ/n) * n^2 * m^2 / ((1-γ)*κ^2) := by gcongr
    _ = _ := by field_simp; ring

theorem barrier_step_envelope (γ κ n m β : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (hk : 0 < κ)
    (hn : 1 ≤ n) (hm : 0 < m) (hb : β ≤ 8 * γ / (1-γ)^3 + 2 * κ / n) (hu : κ ≤ 1) :
    8 * β * n^2 * m^2 / ((1-γ) * κ^2) ≤ 80 * n^2 * m^2 / ((1-γ)^4 * κ^2) := by
  have hd := sub_pos.mpr hlt
  have hp : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hh : (1-γ)^3 * κ ≤ n :=
    (mul_le_one₀ (pow_le_one₀ hd.le (by linarith)) hk.le hu).trans hn
  have hu' : 16*n*m^2 / ((1-γ)*κ) ≤ 16*n^2*m^2 / ((1-γ)^4*κ^2) := by
    field_simp
    nlinarith
  refine (barrier_beta_cost γ κ n m β hγ hlt hk hn hm hb).trans ?_
  refine (add_le_add le_rfl hu').trans_eq ?_
  ring

end BanditRLProof.PolicyGradient
