import BanditRLProof.OnlineONSGuarantee
import BanditRLProof.OnlineNewtonPotential

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 123, the unnumbered regret inequalities after Lemma 7.29.
Relate the eigenvalues of the unscaled Gram sum to the squared Euclidean lengths of the observations.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def slopeSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) : ι → ℝ :=
  (prefixFeatureGram_isHermitian (fun i => (g i).ofLp) T).eigenvalues

theorem slope_spectrum_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) (j : ι) :
    0 ≤ slopeSpectrum g T j := by
  exact (prefix_gram_psd (fun i => (g i).ofLp) T).eigenvalues_nonneg j

theorem slope_spectrum_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ∑ j, slopeSpectrum g T j = ∑ i ∈ range T, ‖g i‖^2 := by
  unfold slopeSpectrum
  erw [← (prefixFeatureGram_isHermitian (fun i => (g i).ofLp) T).trace_eq_sum_eigenvalues,
    trace_prefixFeatureGram]
  refine sum_congr rfl fun i _ => ?_
  have h : inner ℝ (g i) (g i) = (g i).ofLp ⬝ᵥ (g i).ofLp :=
    (EuclideanSpace.inner_eq_star_dotProduct _ _).trans (by rw [star_trivial])
  exact h.symm.trans (real_inner_self_eq_norm_sq _)

theorem slope_spectrum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∑ j, slopeSpectrum g T j ≤ T * L^2 := by
  rw [slope_spectrum_trace]
  calc
    _ ≤ ∑ _i ∈ range T, L^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i (mem_range.mp hi)) _
    _ = T * L^2 := by simp

theorem slope_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    (∑ j, slopeSpectrum g T j) = 0 ↔ ∀ i < T, g i = 0 := by
  rw [slope_spectrum_trace, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖g i‖)]
  simp

end BanditRL.OnlineLearning.Leader
