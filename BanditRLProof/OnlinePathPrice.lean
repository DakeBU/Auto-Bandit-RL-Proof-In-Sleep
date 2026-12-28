import BanditRLProof.OnlineOffsetWindow

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Bound both factors of the wealth estimate using the realized sum.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace BanditRL.OnlineLower

def imbalancePrice (T : ℕ) (L s : ℝ) : ℝ :=
  3/2 * (|s|/(L*Real.sqrt T)+1)

theorem path_exponential (T q : ℕ) (ht : 1 ≤ T) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L)
    (hg : 2*(q:ℝ)*L ≤ |ktPrefix c T|) :
    Real.exp ((T:ℝ)*bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ≤
      fixedFactor c T (empiricalRate c T L) := by
  rw [empirical_kl_abs c T L hL ht hc, Real.exp_le_exp]
  obtain ⟨ha,hb⟩ := offset_window T q ht L hL c hc hg
  exact mul_le_mul_of_nonneg_left (fair_gap_mono _ _ (by positivity) ha hb) (by positivity)

theorem imbalance_price_bound (T : ℕ) (ht : 1 ≤ T) (q : ℕ) (L s : ℝ)
    (hL : 0 < L) (hg : 2*(q:ℝ)*L ≤ |s|) :
    3/2 * (2*(q:ℝ)/Real.sqrt T+1) ≤ imbalancePrice T L s := by
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hr := Real.sqrt_pos_of_pos hT
  unfold imbalancePrice
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  apply (div_le_div_iff₀ hr (mul_pos hL hr)).2
  convert mul_le_mul_of_nonneg_right hg hr.le using 1
  ring

theorem path_wealth_comparison (T q : ℕ) (ht : 1 ≤ T) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L)
    (hg : 2*(q:ℝ)*L ≤ |ktPrefix c T|) (ε : ℝ) (he : 0 ≤ ε) :
    3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp ((T:ℝ)*bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ≤
      imbalancePrice T L (ktPrefix c T) * (ε * fixedFactor c T (empiricalRate c T L)) := by
  have hu := imbalance_price_bound T ht q L (ktPrefix c T) hL hg
  have hv := path_exponential T q ht L hL c hc hg
  have hk : 0 ≤ imbalancePrice T L (ktPrefix c T) := by unfold imbalancePrice; positivity
  rw [show 3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) =
    3/2 * (2*(q:ℝ)/Real.sqrt T+1) * ε by ring, mul_assoc]
  exact mul_le_mul hu (mul_le_mul_of_nonneg_left hv he) (by positivity) hk

end BanditRL.OnlineLower
