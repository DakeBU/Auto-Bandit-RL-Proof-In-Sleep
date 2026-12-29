import BanditRLProof.OnlineScaledFraction

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Recover the value from either the count or the magnitude of the sum.
-/

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineKT

theorem empirical_kl_count (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L) (ht : 1 ≤ T)
    (hc : ∀ i < T, c i = -L ∨ c i = L) :
    let k := ((range T).filter (fun i => c i = L)).card
    empiricalRate c T L = (2*(k:ℝ)-T)/(L*T) ∧
      fixedFactor c T (empiricalRate c T L) =
        Real.exp ((T:ℝ)*bernoulliKLCore ((k:ℝ)/T) (1/2)) := by
  intro k
  have hp : 0 < (T:ℝ) := by positivity
  have eq : ktPrefix c T = L*(2*(k:ℝ)-T) := binary_prefix_eq_count c T L hc
  constructor
  · rw [empiricalRate,eq]
    field_simp
  rw [empirical_factor c T L hL,best_identity ht (rescale_signs c T L hL hc),
    rescale_prefix,eq]
  congr 3
  field_simp
  ring

theorem fair_offset_reflection (x : ℝ) :
    bernoulliKLCore (1/2+x) (1/2) = bernoulliKLCore (1/2+|x|) (1/2) := by
  rw [fair_entropy_gap,fair_entropy_gap]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,show (1:ℝ)/2 + -x = 1-(1/2+x) by ring,Real.binEntropy_one_sub]

theorem empirical_kl_abs (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L) (ht : 1 ≤ T)
    (hc : ∀ i < T, c i = -L ∨ c i = L) :
    fixedFactor c T (empiricalRate c T L) =
      Real.exp ((T:ℝ)*bernoulliKLCore (1/2+|ktPrefix c T|/(2*L*T)) (1/2)) := by
  have hp : 0 < (T:ℝ) := by positivity
  rw [empirical_factor c T L hL,best_identity ht (rescale_signs c T L hL hc),
    rescale_prefix,fair_offset_reflection,abs_div,abs_div,
    abs_of_pos hL,abs_of_pos (by positivity : 0 < 2*(T:ℝ))]
  congr 3
  field_simp

end BanditRL.OnlineKT
