import BanditRLProof.OnlineCoinLower
import BanditRLProof.OnlineScaledPeak
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Place the required and realized offsets on the same side of the fair coin.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace BanditRL.OnlineLower

theorem fair_gap_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    bernoulliKLCore (1/2+x) (1/2) ≤ bernoulliKLCore (1/2+y) (1/2) := by
  rw [fair_entropy_gap, fair_entropy_gap]
  apply sub_le_sub_left
  apply Real.binEntropy_strictAntiOn.antitoneOn
  · constructor <;> norm_num <;> linarith
  · constructor <;> norm_num <;> linarith
  · linarith

theorem scaled_prefix_cap (T : ℕ) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L) :
    |ktPrefix c T| ≤ L*T := by
  refine (abs_sum_le_sum_abs c (range T)).trans ?_
  calc
    ∑ i ∈ range T, |c i| = ∑ _i ∈ range T, L := by
      apply sum_congr rfl
      intro i hi
      rcases hc i (mem_range.mp hi) with h | h <;> simp [h, abs_of_pos hL]
    _ ≤ L*T := by simp [mul_comm]

theorem offset_window (T q : ℕ) (ht : 1 ≤ T) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L)
    (hg : 2*(q:ℝ)*L ≤ |ktPrefix c T|) :
    (q:ℝ)/T ≤ |ktPrefix c T|/(2*L*T) ∧ |ktPrefix c T|/(2*L*T) ≤ 1/2 := by
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hd : (0:ℝ) < 2*L*T := by positivity
  constructor
  · apply (div_le_div_iff₀ hT hd).2
    convert mul_le_mul_of_nonneg_right hg hT.le using 1
    ring
  · apply (div_le_div_iff₀ hd (by norm_num : (0:ℝ) < 2)).2
    linarith [scaled_prefix_cap T L hL c hc]

end BanditRL.OnlineLower
