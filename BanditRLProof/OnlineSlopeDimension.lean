import BanditRLProof.OnlineSpectralMean

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 123, the unnumbered regret inequalities after Lemma 7.29.
Estimate the spectral sum using the ambient dimension or the number of positive eigenvalues, including the all-zero case.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def positiveModes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) : Finset ι :=
  univ.filter fun j => 0 < slopeSpectrum g T j

theorem spectral_energy_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card ι)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card ι : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((Fintype.card ι : ℝ) * ρ)) := by
  have hs : (univ : Finset ι).Nonempty := card_pos.mp (by simpa using hd)
  simpa only [card_univ] using
    spectral_subset_bound hρ hμ g T univ hs (fun j hj => (hj (mem_univ j)).elim)

theorem spectral_positive_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hne : ∃ i < T, g i ≠ 0) :
    slopeLogSum ρ μ g T ≤
      ((positiveModes g T).card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / (((positiveModes g T).card : ℝ) * ρ)) := by
  have hz (j : ι) (hj : j ∉ positiveModes g T) : slopeSpectrum g T j = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (slope_spectrum_nonneg g T j)
    exact fun hp => hj (mem_filter.mpr ⟨mem_univ j,hp⟩)
  have hs : (positiveModes g T).Nonempty := by
    by_contra he
    have ht : (∑ j, slopeSpectrum g T j) = 0 :=
      sum_eq_zero (fun j _ => hz j fun hj => he ⟨j,hj⟩)
    obtain ⟨i,hi,hi'⟩ := hne
    exact hi' ((slope_trace_zero g T).mp ht i hi)
  exact spectral_subset_bound hρ hμ g T _ hs hz

theorem spectral_dimension_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card ι)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card ι : ℝ) * Real.log (1 + μ * T * L^2 / ((Fintype.card ι : ℝ) * ρ)) := by
  have hd' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hd
  have he := slope_spectrum_le g T hb
  rw [slope_spectrum_trace] at he
  refine (spectral_energy_bound hρ hμ hd g T).trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (mul_pos hd' hρ).le
  rw [mul_assoc μ (T:ℝ)]
  exact mul_le_mul_of_nonneg_left he hμ.le

theorem spectrum_cost_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    slopeLogSum ρ μ g T = 0 ↔ ∀ i < T, g i = 0 := by
  have hn (j : ι) : 0 ≤ Real.log (1 + μ * slopeSpectrum g T j / ρ) :=
    Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hμ.le (slope_spectrum_nonneg g T j)) hρ.le))
  constructor
  · intro h
    apply (slope_trace_zero g T).mp
    refine sum_eq_zero fun j _ => ?_
    have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hn i)).mp h j (mem_univ j)
    have hl := slope_spectrum_nonneg g T j
    by_contra hz
    have hp : 0 < μ * slopeSpectrum g T j / ρ := by positivity
    exact (Real.log_pos (lt_add_of_pos_right 1 hp)).ne' he
  · intro h
    have hz := (slope_trace_zero g T).mpr h
    have hu := spectral_linear_bound hρ hμ g T
    rw [← slope_spectrum_trace,hz,mul_zero,zero_div] at hu
    exact le_antisymm hu (sum_nonneg fun j _ => hn j)

end BanditRL.OnlineLearning.Leader
