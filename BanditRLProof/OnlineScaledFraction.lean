import BanditRLProof.OnlineScaledSigns

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Find a maximizing fraction even when it sits at an endpoint.
-/

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineKT

def empiricalRate (c : ℕ → ℝ) (T : ℕ) (L : ℝ) : ℝ :=
  ktPrefix c T / (L^2*T)

theorem empirical_factor (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L) :
    fixedFactor c T (empiricalRate c T L) = bestFactor (fun i => c i/L) T := by
  rw [rescale_factor c T L hL,bestFactor,rescale_prefix,empiricalRate]
  congr 1
  by_cases ht : T = 0
  · simp [ht]
  field_simp

theorem scaled_maximum (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L) (ht : 1 ≤ T)
    (hc : ∀ i < T, c i = -L ∨ c i = L) (ε : ℝ) (he : 0 ≤ ε) :
    empiricalRate c T L ∈ Set.Icc (-1/L) (1/L) ∧
    IsGreatest ((fun z => ε * fixedFactor c T z) '' Set.Icc (-1/L) (1/L))
      (ε * fixedFactor c T (empiricalRate c T L)) := by
  have h := binary_peak (fun i => c i/L) T ht (rescale_signs c T L hL hc)
  have eq : empiricalRate c T L * L = ktPrefix (fun i => c i/L) T / T := by
    rw [rescale_prefix,empiricalRate]
    field_simp
  have hb : empiricalRate c T L ∈ Set.Icc (-1/L) (1/L) :=
    (rescale_range _ _ hL).mpr (eq.symm ▸ h.1)
  refine ⟨hb,⟨_,hb,rfl⟩,?_⟩
  rintro _ ⟨β,hβ,rfl⟩
  change ε * fixedFactor c T β ≤ _
  rw [empirical_factor c T L hL,rescale_factor c T L hL]
  exact mul_le_mul_of_nonneg_left (h.2.1.2 ⟨_,(rescale_range _ _ hL).mp hβ,rfl⟩) he

end BanditRL.OnlineKT
