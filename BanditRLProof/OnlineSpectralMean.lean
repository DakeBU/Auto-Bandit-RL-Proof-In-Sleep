import BanditRLProof.OnlineSlopeTrace

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 123, the unnumbered regret inequalities after Lemma 7.29.
Use the arithmetic and geometric means to bound a sum of logarithms on any set of coordinates containing the nonzero spectrum.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def slopeLogSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ μ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) : ℝ :=
  ∑ j, Real.log (1 + μ * slopeSpectrum g T j / ρ)

theorem log_arithmetic_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ) (hy : ∀ j ∈ s, 0 < y j) :
    ∑ j ∈ s, Real.log (y j) ≤ (s.card : ℝ) * Real.log ((∑ j ∈ s, y j) / s.card) := by
  have hp := finset_prod_le_pow_sum_div_card_of_nonneg s hs y (fun j hj => (hy j hj).le)
  have hp' := Real.log_le_log (prod_pos hy) hp
  rw [Real.log_prod (fun j hj => (hy j hj).ne'),Real.log_pow] at hp'
  exact hp'

theorem log_shift_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) :
    ∑ j ∈ s, Real.log (1 + μ * a j / ρ) ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ j ∈ s, a j) / ((s.card : ℝ) * ρ)) := by
  have hp (j : ι) (hj : j ∈ s) : 0 < 1 + μ * a j / ρ :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hμ.le (ha j hj)) hρ.le)
  have h := log_arithmetic_mean s hs _ hp
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have he : (∑ j ∈ s, (1 + μ * a j / ρ)) / s.card =
      1 + μ * (∑ j ∈ s, a j) / ((s.card : ℝ) * ρ) := by
    rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul]
    field_simp
  rwa [he] at h

theorem spectral_subset_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (hz : ∀ j, j ∉ s → slopeSpectrum g T j = 0) :
    slopeLogSum ρ μ g T ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((s.card : ℝ) * ρ)) := by
  have he : ∑ j ∈ s, slopeSpectrum g T j = ∑ j, slopeSpectrum g T j :=
    sum_subset (subset_univ s) (fun j _ h => hz j h)
  have hl : ∑ j ∈ s, Real.log (1 + μ * slopeSpectrum g T j / ρ) = slopeLogSum ρ μ g T := by
    unfold slopeLogSum
    refine sum_subset (subset_univ s) fun j _ h => ?_
    simp [hz j h]
  have h := log_shift_mean hρ hμ s hs (slopeSpectrum g T) (fun j _ => slope_spectrum_nonneg g T j)
  rwa [he,slope_spectrum_trace,hl] at h

theorem spectral_linear_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    slopeLogSum ρ μ g T ≤ μ * (∑ i ∈ range T, ‖g i‖^2) / ρ := by
  rw [← slope_spectrum_trace, mul_sum, sum_div]
  refine sum_le_sum fun j _ => ?_
  have hn := slope_spectrum_nonneg g T j
  have hp : 0 < 1 + μ * slopeSpectrum g T j / ρ := by positivity
  simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hp

end BanditRL.OnlineLearning.Leader
